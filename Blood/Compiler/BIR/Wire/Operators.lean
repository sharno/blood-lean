import Blood.Compiler.BIR.Wire.Place

namespace Blood.Compiler.BIR.Wire
open Codec

/-- Passing convention is part of the call and the function signature. -/
inductive Convention where
  /-- Read only. -/
  | read
  /-- Transfer temporary exclusive access. -/
  | inout
  /-- Consume an argument. -/
  | move
deriving Repr, DecidableEq

/-- Three distinct parameter conventions. -/
def convention : Codec Convention := enumeration [.read, .inout, .move]

/-- Constants inside a function frame. -/
inductive Literal where
  /-- Unit with no payload. -/
  | unit
  /-- Boolean literal. -/
  | bool (value : Bool)
  /-- Raw numeric bits with an explicit format. -/
  | scalar (ty : ScalarKind) (bits : Word)
deriving Repr, DecidableEq

/-- Exact literal spelling. -/
def literalValue : Codec Literal :=
  tagged (fun
    | .unit => [0]
    | .bool b => 1 :: flag.pack b
    | .scalar ty bits => 2 :: (scalar ⊗ word).pack (ty, bits)) fun
    | 0 => constant .unit
    | 1 => arm flag .bool
    | 2 => arm (scalar ⊗ word) (fun (ty, bits) => .scalar ty bits)
    | _ => reject

/-- The opcode carries the exact overflow policy selected by the
optimizer. Checked, wrapping and proof-dependent cases must remain
distinguishable after deserialization. -/
inductive Binary where
  /-- Trap on addition overflow. -/
  | addChecked
  /-- Trap on subtraction overflow. -/
  | subChecked
  /-- Trap on multiplication overflow. -/
  | mulChecked
  /-- Check the divisor for division. -/
  | divChecked
  /-- Check the divisor for remainder. -/
  | remChecked
  /-- Wrapping sum. -/
  | addWrap
  /-- Wrapping difference. -/
  | subWrap
  /-- Wrapping product. -/
  | mulWrap
  /-- High word of a product. -/
  | mulHigh
  /-- Bitwise AND. -/
  | bitAnd
  /-- Bitwise OR. -/
  | bitOr
  /-- Bitwise exclusive OR. -/
  | bitXor
  /-- Check the count before shifting left. -/
  | shlChecked
  /-- Check the count before shifting right. -/
  | shrChecked
  /-- Rotate right. -/
  | rotateRight
  /-- Rotate left. -/
  | rotateLeft
  /-- Floating-point sum. -/
  | floatAdd
  /-- Floating-point difference. -/
  | floatSub
  /-- Floating-point product. -/
  | floatMul
  /-- Floating-point division. -/
  | floatDiv
  /-- Floating-point remainder. -/
  | floatRem
  /-- Equality. -/
  | eq
  /-- Inequality. -/
  | ne
  /-- Strictly less than. -/
  | lt
  /-- Less than or equal. -/
  | le
  /-- Strictly greater than. -/
  | gt
  /-- Greater than or equal. -/
  | ge
  /-- Addition under an overflow exclusion proof. -/
  | addNoWrap
  /-- Subtraction under an overflow exclusion proof. -/
  | subNoWrap
  /-- Multiplication under an overflow exclusion proof. -/
  | mulNoWrap
  /-- Division with proved divisor conditions. -/
  | divNonZero
  /-- Remainder with proved divisor conditions. -/
  | remNonZero
  /-- Left shift with a proved count. -/
  | shlInRange
  /-- Right shift with a proved count. -/
  | shrInRange
  /-- Left shift with a masked count. -/
  | shlWrap
  /-- Right shift with a masked count. -/
  | shrWrap
  /-- Low word of a carry-less product. -/
  | clmul
deriving Repr, DecidableEq

/-- Consecutive v30 discriminants of all binary opcodes. -/
def binary : Codec Binary :=
  enumeration [.addChecked, .subChecked, .mulChecked, .divChecked, .remChecked,
    .addWrap, .subWrap, .mulWrap, .mulHigh, .bitAnd, .bitOr, .bitXor, .shlChecked,
    .shrChecked, .rotateRight, .rotateLeft, .floatAdd, .floatSub, .floatMul, .floatDiv,
    .floatRem, .eq, .ne, .lt, .le, .gt, .ge, .addNoWrap, .subNoWrap, .mulNoWrap,
    .divNonZero, .remNonZero, .shlInRange, .shrInRange, .shlWrap, .shrWrap, .clmul]

/-- An argument is passed by register or directly from storage. -/
inductive Argument where
  /-- Pass a computed value with a specified convention. -/
  | value (reg : Id .reg) (mode : Convention)
  /-- Pass an addressable argument. -/
  | address (loc : Place) (mode : Convention)
deriving Repr, DecidableEq

/-- Encode the call-site operand mode and convention. -/
def argument : Codec Argument :=
  tagged (fun
    | .value r m => 0 :: (idOf .reg ⊗ convention).pack (r, m)
    | .address p m => 1 :: (place ⊗ convention).pack (p, m)) fun
    | 0 => arm (idOf .reg ⊗ convention) (fun (r, m) => .value r m)
    | 1 => arm (place ⊗ convention) (fun (p, m) => .address p m)
    | _ => reject

end Blood.Compiler.BIR.Wire
