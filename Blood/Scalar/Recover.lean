import Blood.Scalar.Operators
import Blood.Scalar.Trace
import Blood.Scalar.Translation

/-! Recovering expressions from imperative scalar code. The proposed
instruction must re-encode to the original action, so the recognizer is
outside the semantic proof. Transfer of occupancy and loans is checked
separately on the unmodified compiler instruction. -/
namespace Blood.Scalar.Recover
open Blood.Compiler

/-- Word and branch temporaries have distinct uses. -/
inductive Binding (k : ABI) where
  /-- Residual word expression. -/
  | word (expr : Expr k)
  /-- The comparison consumed by a conditional edge. -/
  | greater (x y : Expr k)

/-- A partial assignment to temporaries, shadowing previous definitions. -/
abbrev Env (k : ABI) := Nat → Option (Binding k)

variable {k : ABI}

/-- Read a word temporary, excluding comparisons. -/
def Env.word (ρ : Env k) (i : Nat) : Option (Expr k) := do
  let .word v ← ρ i | none
  return v

/-- Word instructions that can be replayed against source expressions. -/
inductive Instruction : ABI → Type where
  /-- Load a literal that fits in its type. -/
  | literal {k : ABI} (dst : Nat) (n : U64) : Instruction k
  /-- Read a formal. -/
  | param {k : ABI} (dst : Nat) (name : Var k) : Instruction k
  /-- Transfer between temporaries. -/
  | copy {k : ABI} (dst src : Nat) : Instruction k
  /-- Binary arithmetic, including checked operations. -/
  | binary {k : ABI} (dst : Nat) (op : Operator) (x y : Nat) : Instruction k
  /-- Produce a branch predicate. -/
  | greater {k : ABI} (dst x y : Nat) : Instruction k
  /-- Index the first argument. -/
  | index (dst i : Nat) : Instruction .slice
  /-- No word operation at a scope boundary. -/
  | endScope {k : ABI} : Instruction k

/-- Every word operator has a unique encoding in this subset. -/
def opcode : Operator → Binary
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem
  | .shl => .shl
  | .shr => .shr
  | .bitAnd => .bitAnd
  | .bitOr => .bitOr
  | .bitXor => .bitXor

theorem decoded (op : Operator) : decodeOperator (opcode op) = some op := by cases op <;> rfl

/-- The formal slot for each name. -/
def position : {k : ABI} → Var k → Nat
  | _, .only => 0
  | _, .left => 0
  | _, .right => 1
  | _, .index => 1

/-- Actual indexed place, including the register used for its subscript. -/
def element (i : Nat) : Compiler.Place := ⟨.local 0, [.index i]⟩

/-- Division and remainder check zero even inside a wrapping definition.
The checked-body projection marks these instructions as trapping. -/
def policy (mode : Mode) : Operator → Mode
  | .div | .rem => .checked
  | .add | .sub | .mul | .shl | .shr | .bitAnd | .bitOr | .bitXor => mode

theorem policy_correct (mode : Mode) (op : Operator) (x y : U64) :
    op.eval (policy mode op) x y = op.eval mode x y := by cases op <;> rfl

/-- Reconstruct the entire payload action. Validators check equality with
the original, including indices and the checked or wrapping policy. -/
def Instruction.action (mode : Mode) : {k : ABI} → Instruction k → Action
  | _, .literal dst n => .literal dst n.val
  | _, .param dst v => .copy (slot (position v)) (temp dst)
  | _, .copy dst src => .copy (temp src) (temp dst)
  | _, .binary dst op x y => .binary dst (opcode op) (policy mode op).code x y
  | _, .greater dst x y => .binary dst .gt mode.code x y
  | _, .index dst i => .copy (element i) (temp dst)
  | _, .endScope => .endScope

private def source (dst : Nat) : (k : ABI) → Compiler.Place → Option (Instruction k)
  | _, ⟨.temp t, []⟩ => some (.copy dst t)
  | .unary, ⟨.local 0, []⟩ => some (.param dst .only)
  | .binary, ⟨.local 0, []⟩ => some (.param dst .left)
  | .binary, ⟨.local 1, []⟩ => some (.param dst .right)
  | .slice, ⟨.local 1, []⟩ => some (.param dst .index)
  | .slice, ⟨.local 0, [.index i]⟩ => some (.index dst i)
  | _, _ => none

private def guess (k : ABI) : Action → Option (Instruction k)
  | .copy p ⟨.temp dst, []⟩ => source dst k p
  | .copy .. => none
  | .literal dst n => if h : n < 2^64 then some (.literal dst ⟨n, h⟩) else none
  | .binary dst .gt _ x y => some (.greater dst x y)
  | .binary dst op _ x y => (decodeOperator op).map (.binary dst · x y)
  | .endScope => some .endScope

/-- The executable recognizer supplies its own inverse witness. -/
def recover (k : ABI) (mode : Mode) (op : Action) :
    Option {i : Instruction k // i.action mode = op} := do
  let i ← guess k op
  if h : i.action mode = op then return ⟨i, h⟩ else none

/-- The effect on symbolic bindings and on the order of evaluations. -/
inductive Update (k : ABI) where
  /-- Nothing visible to word computation. -/
  | skip
  /-- A total read, copy or comparison. -/
  | bind (dst : Nat) (rhs : Binding k)
  /-- A computation whose position in the evaluation order matters. -/
  | visit (dst : Nat) (expr : Expr k)

/-- Compute only with previously recovered operands of the required type. -/
def Instruction.replay : {k : ABI} → Instruction k → Env k → Option (Update k)
  | _, .literal dst n, _ => some (.bind dst (.word (.lit n)))
  | _, .param dst v, _ => some (.bind dst (.word (.var v)))
  | _, .copy dst src, ρ => do return .bind dst (.word (← ρ.word src))
  | _, .binary dst op x y, ρ => do return .visit dst (.binary op (← ρ.word x) (← ρ.word y))
  | _, .greater dst x y, ρ => do return .bind dst (.greater (← ρ.word x) (← ρ.word y))
  | _, .index dst i, ρ => do return .visit dst (.read (← ρ.word i))
  | _, .endScope, _ => some .skip

/-- Record the new value with immutable shadowing of the destination. -/
def Env.put (ρ : Env k) (dst : Nat) (value : Binding k) : Env k :=
  fun t => if t = dst then some value else ρ t

/-- Bindings for the next instruction. -/
def Update.after (ρ : Env k) : Update k → Env k
  | .skip => ρ
  | .bind dst v => ρ.put dst v
  | .visit dst e => ρ.put dst (.word e)

/-- Trace prefix for an individual instruction. -/
def Update.before (next : Trace k) : Update k → Trace k
  | .skip | .bind .. => next
  | .visit _ e => .visit e next

end Blood.Scalar.Recover
