import Blood.Compiler.Values

/-! Executable unsigned scalar semantics. A permitted trap is an observable
outcome. Missing operands and failed ownership checks remain stuck. -/
namespace Blood.Compiler

/-- Explicit runtime traps of the concrete scalar machine. -/
inductive Trap where
  /-- The current index is outside its collection. -/
  | bounds (p : Place)
  /-- Checked arithmetic would exceed the word range. -/
  | overflow
  /-- A checked shift has an excessive count. -/
  | shift
  /-- Division and remainder both require a nonzero divisor. -/
  | zeroDivisor
  /-- A trap block supplied by the graph. -/
  | explicit
deriving DecidableEq

/-- The modulus of a 64-bit unsigned operation. -/
abbrev modulus : Nat := 2^64

/-- Retain the low word even when the mathematical result is larger. -/
def narrow (n : Nat) : Except Trap Nat := .ok (n % modulus)

/-- Apply the arithmetic policy to a nonnegative result. -/
def unsigned (mode : Overflow) (n : Nat) : Except Trap Nat :=
  match mode with
  | .checked => if n < modulus then .ok n else .error .overflow
  | .wrap => narrow n

/-- Check or mask a count before performing a word shift. -/
def shift (mode : Overflow) (count : Nat) (f : Nat → Nat) : Except Trap Nat :=
  match mode with
  | .checked => if count < 64 then narrow (f count) else .error .shift
  | .wrap => narrow (f (count % 64))

private def boolean (b : Bool) : Except Trap Nat := .ok (if b then 1 else 0)

/-- Unsigned arithmetic and comparisons in the pre-codegen graph. A wrapped
subtraction adds one modulus before subtracting to avoid natural truncation. -/
def Binary.eval (mode : Overflow) (x y : Nat) : Binary → Except Trap Nat
  | .add => unsigned mode (x + y)
  | .sub => match mode with
    | .checked => if y ≤ x then .ok (x - y) else .error .overflow
    | .wrap => narrow (x + modulus - y)
  | .mul => unsigned mode (x * y)
  | .div => if y = 0 then .error .zeroDivisor else .ok (x / y)
  | .rem => if y = 0 then .error .zeroDivisor else .ok (x % y)
  | .shl => shift mode y (x <<< ·)
  | .shr => shift mode y (x >>> ·)
  | .bitAnd => narrow (x &&& y)
  | .bitOr => narrow (x ||| y)
  | .bitXor => narrow (x ^^^ y)
  | .eq => boolean (x == y)
  | .ne => boolean (x != y)
  | .lt => boolean (decide (x < y))
  | .le => boolean (decide (x ≤ y))
  | .gt => boolean (decide (x > y))
  | .ge => boolean (decide (x ≥ y))

private theorem reduced (n : Nat) : n % modulus < modulus := Nat.mod_lt n (by decide)

/-- Every ordinary result fits the comparison or arithmetic destination. -/
theorem Binary.fits {kind : Binary} {mode : Overflow} {x y n : Nat}
    (left : x < modulus) (right : y < modulus) (ok : kind.eval mode x y = .ok n) :
    kind.output.fits n := by
  cases kind <;> simp only [eval, Binary.output, Ty.fits, unsigned, narrow, shift,
    boolean, Except.ok.injEq] at ok ⊢
  case div =>
    split at ok
    · contradiction
    · cases ok
      exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) left
  case rem =>
    split at ok
    · contradiction
    · cases ok
      exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))) right
  all_goals
    first
    | (subst n; exact reduced _)
    | (subst n; split <;> decide)
    | (cases mode <;> simp only [Except.ok.injEq] at ok <;> try (subst n; exact reduced _))
  all_goals
    split at ok <;> cases ok
    first | exact reduced _ | assumption | exact Nat.lt_of_le_of_lt (Nat.sub_le x y) left

/-- A checked addition traps precisely beyond the largest unsigned value. -/
theorem add_traps (x y : Nat) :
    Binary.add.eval .checked x y = .error .overflow ↔ modulus ≤ x + y := by
  simp [Binary.eval, unsigned]

theorem sub_traps (x y : Nat) :
    Binary.sub.eval .checked x y = .error .overflow ↔ x < y := by
  simp [Binary.eval]

theorem wrapped_add (x y : Nat) :
    Binary.add.eval .wrap x y = .ok ((x + y) % modulus) := rfl

theorem division_traps (mode : Overflow) (x y : Nat) :
    Binary.div.eval mode x y = .error .zeroDivisor ↔ y = 0 := by
  simp [Binary.eval]

end Blood.Compiler
