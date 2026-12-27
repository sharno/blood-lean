import Blood.Prove.Numeric.Types

namespace Blood.Prove.Numeric
open Surface (Op PrefixOp)
variable {Γ : Context}

/-- Checked arithmetic returns no value on overflow or division by zero.
The wrapping method calls below use UInt64 or Int64 directly. -/
def narrow (x : Nat) : Option UInt64 :=
  if x < 2^64 then some (UInt64.ofNat x) else none

/-- Decode a literal using its suffix, or the context if there is none. -/
def number (text : String) (expected : Option Kind) : Option (Term Γ) := do
  let (digits, suffix) := text.toList.span Char.isDigit
  guard (!digits.isEmpty)
  let n := digits.foldl (fun acc c => 10 * acc + (c.toNat - '0'.toNat)) 0
  let type ← match String.ofList suffix with
    | "" => expected
    | "i64" => some Kind.sint
    | "u64" => some .uint
    | "u8" => some .byte
    | _ => none
  match type with
  | .sint =>
    guard (n < 2^63)
    return literal .sint (Int64.ofNat n)
  | .uint => return literal .uint (← narrow n)
  | .byte =>
    guard (n < 256)
    return literal .byte (UInt8.ofNat n)
  | .bool | .span | .tagged | .neResult | .tightening | .verdict
  | .arithmetic | .division | .comparison | .policy | .bound
  | .delta | .ordered | .mulSub | .wide | .maybe _ | .pair .. => none

/-- Standard library constants used by the proof kernel. -/
def constant : String → String → Option (Term Γ)
  | "i64", "MAX" => some (literal .sint Int64.maxValue)
  | "i64", "MIN" => some (literal .sint Int64.minValue)
  | "u64", "MAX" => some (literal .uint (UInt64.ofNat (2^64-1)))
  | _, _ => none

/-- Select a field of the interval record. -/
def field : Term Γ → String → Option (Term Γ)
  | ⟨.wide, p⟩, "lo" => some (unary p .uint fun r => some r.lo)
  | ⟨.wide, p⟩, "hi" => some (unary p .uint fun r => some r.hi)
  | ⟨.span, s⟩, "lo" => some (unary s .uint fun r => some r.lo)
  | ⟨.span, s⟩, "hi" => some (unary s .uint fun r => some r.hi)
  | _, _ => none

/-- The signed division precondition is shared with remainder. -/
def signedQuotient (f : Int64 → Int64 → Int64) (a b : Int64) : Option Int64 :=
  if b = 0 || (a = Int64.minValue && b = -1) then none else some (f a b)

/-- Operators on signed words. -/
private def signed (a b : Code Γ .sint) : Op → Option (Term Γ)
  | .add => some (binary a b .sint fun x y => represent (x.toInt + y.toInt))
  | .sub => some (binary a b .sint fun x y => represent (x.toInt - y.toInt))
  | .mul => some (binary a b .sint fun x y => represent (x.toInt * y.toInt))
  | .div => some (binary a b .sint (signedQuotient (· / ·)))
  | .rem => some (binary a b .sint (signedQuotient (· % ·)))
  | .eq => some (binary a b .bool fun x y => some (decide (x = y)))
  | .ne => some (binary a b .bool fun x y => some (x != y))
  | .ge => some (binary a b .bool fun x y => some (decide (x ≥ y)))
  | .gt => some (binary a b .bool fun x y => some (decide (x > y)))
  | .le => some (binary a b .bool fun x y => some (decide (x ≤ y)))
  | .lt => some (binary a b .bool fun x y => some (decide (x < y)))
  | .bitXor => some (binary a b .sint fun x y => some (x ^^^ y))
  | .or | .and | .shl | .shr | .bitOr | .bitAnd => none

/-- Both operands are evaluated as words before checked subtraction. -/
def subtract (x y : UInt64) : Option UInt64 := if x < y then none else some (x - y)

/-- The unsigned primitive has a defined result only for nonzero divisors. -/
def divide (x y : UInt64) : Option UInt64 := if y = 0 then none else some (x / y)

/-- Operators on unsigned words. Arithmetic can fail even when the later
conversion of the result to a narrower user interval would have clamped it. -/
private def unsigned (a b : Code Γ .uint) : Op → Option (Term Γ)
  | .add => some (binary a b .uint fun x y => narrow (x.toNat + y.toNat))
  | .sub => some (binary a b .uint subtract)
  | .mul => some (binary a b .uint fun x y => narrow (x.toNat * y.toNat))
  | .div => some (binary a b .uint divide)
  | .rem => some (binary a b .uint fun x y => if y = 0 then none else some (x % y))
  | .shl => some (binary a b .uint fun x y => if y < 64 then some (x <<< y) else none)
  | .shr => some (binary a b .uint fun x y => if y < 64 then some (x >>> y) else none)
  | .bitOr => some (binary a b .uint fun x y => some (x ||| y))
  | .bitAnd => some (binary a b .uint fun x y => some (x &&& y))
  | .bitXor => some (binary a b .uint fun x y => some (x ^^^ y))
  | .eq => some (binary a b .bool fun x y => some (decide (x = y)))
  | .ne => some (binary a b .bool fun x y => some (x != y))
  | .ge => some (binary a b .bool fun x y => some (decide (x ≥ y)))
  | .gt => some (binary a b .bool fun x y => some (decide (x > y)))
  | .le => some (binary a b .bool fun x y => some (decide (x ≤ y)))
  | .lt => some (binary a b .bool fun x y => some (decide (x < y)))
  | .and | .or => none

private def boolean (a b : Code Γ .bool) : Op → Option (Term Γ)
  | .eq => some (binary a b .bool fun x y => some (x == y))
  | .ne => some (binary a b .bool fun x y => some (x != y))
  | .or => some (branch a (fun _ => some true) b)
  | .and => some (branch a b (fun _ => some false))
  | .lt | .le | .gt | .ge | .add | .sub | .mul | .div | .rem | .shl | .shr
  | .bitAnd | .bitOr | .bitXor => none

/-- Resolve the overload from the operand types, requiring equal types. -/
def operation (op : Op) (lhs rhs : Term Γ) : Option (Term Γ) := do
  match lhs with
  | ⟨.sint, a⟩ => signed a (← rhs.expect .sint) op
  | ⟨.uint, a⟩ => unsigned a (← rhs.expect .uint) op
  | ⟨.bool, a⟩ => boolean a (← rhs.expect .bool) op
  | ⟨.byte, a⟩ => do
    let b ← rhs.expect .byte
    match op with
    | .eq => return binary a b .bool fun x y => some (decide (x = y))
    | .lt => return binary a b .bool fun x y => some (decide (x < y))
    | .gt => return binary a b .bool fun x y => some (decide (x > y))
    | .le => return binary a b .bool fun x y => some (decide (x ≤ y))
    | .ge => return binary a b .bool fun x y => some (decide (x ≥ y))
    | .ne => return binary a b .bool fun x y => some (decide (x ≠ y))
    | .add | .sub | .mul | .div | .rem | .or | .and
    | .bitAnd | .bitOr | .bitXor | .shl | .shr => none
  | ⟨.tagged, _⟩ | ⟨.neResult, _⟩ | ⟨.tightening, _⟩ | ⟨.verdict, _⟩
  | ⟨.span, _⟩ | ⟨.arithmetic, _⟩ | ⟨.division, _⟩ | ⟨.comparison, _⟩ | ⟨.policy, _⟩
  | ⟨.delta, _⟩ | ⟨.ordered, _⟩ | ⟨.wide, _⟩ | ⟨.mulSub, _⟩
  | ⟨.bound, _⟩ | ⟨.maybe _, _⟩ | ⟨.pair .., _⟩ => none

/-- Supported unary operations, with overflow checking for negation. -/
def prefixOp : PrefixOp → Term Γ → Option (Term Γ)
  | .neg, ⟨.sint, value⟩ => some (unary value .sint fun x => represent (-x.toInt))
  | .not, ⟨.bool, value⟩ => some (unary value .bool fun b => some (!b))
  | .bitNot, ⟨.uint, value⟩ => some (unary value .uint fun x => some (~~~x))
  | _, _ => none

/-- Primitive conversions on words. -/
def conversion : String → Term Γ → Option (Term Γ)
  | "unsigned_abs", ⟨.sint, v⟩ => some (unary v .uint fun x => some (Witness.unsignedAbs x))
  | "wrapping_neg", ⟨.uint, v⟩ => some (unary v .uint fun x => some (-x))
  | "to_u64", ⟨.sint, v⟩ => some (unary v .uint fun x => some x.toUInt64)
  | "to_u64", ⟨.byte, v⟩ => some (unary v .uint fun x => some x.toUInt64)
  | "to_i64", ⟨.uint, v⟩ => some (unary v .sint fun x => some x.toInt64)
  | _, _ => none

/-- The wrapping methods perform no trial checked operation. -/
def wrapping : String → Term Γ → Term Γ → Option (Term Γ)
  | "wrapping_add", ⟨.sint, x⟩, ⟨.sint, y⟩ => some (binary x y .sint fun a b => some (a + b))
  | "wrapping_sub", ⟨.sint, x⟩, ⟨.sint, y⟩ => some (binary x y .sint fun a b => some (a - b))
  | "wrapping_mul", ⟨.sint, x⟩, ⟨.sint, y⟩ => some (binary x y .sint fun a b => some (a * b))
  | "wrapping_add", ⟨.uint, x⟩, ⟨.uint, y⟩ => some (binary x y .uint fun a b => some (a + b))
  | "wrapping_sub", ⟨.uint, x⟩, ⟨.uint, y⟩ => some (binary x y .uint fun a b => some (a - b))
  | "wrapping_mul", ⟨.uint, x⟩, ⟨.uint, y⟩ => some (binary x y .uint fun a b => some (a * b))
  | _, _, _ => none

end Blood.Prove.Numeric
