import Blood.Compiler.Arithmetic

/-! Scalar payload execution is independent of the ownership certification.
The decoder has no access to the static typing judgment. -/
namespace Blood.Compiler

/-- Scalar work performed by an instruction, separate from its effect on
which slots are occupied. -/
inductive Action where
  /-- Transfer the current bits between locations. -/
  | copy (src dst : Place)
  /-- Initialize a register with a literal. -/
  | literal (dst n : Nat)
  /-- Combine two input registers. -/
  | binary (dst : Nat) (kind : Binary) (mode : Overflow) (x y : Nat)
  /-- End local lifetimes and leave their dead payloads inaccessible. -/
  | endScope
deriving DecidableEq

/-- Parse the scalar payload operation from a raw instruction. -/
def Op.action : Op → Option Action
  | .read dst site => some (.copy site.place (temp dst))
  | .fill dst t => some (.copy (temp t) dst)
  | .pure dst (.bits n) [] _ => some (.literal dst n)
  | .pure dst (.binary kind) [.temp x, .temp y] mode => some (.binary dst kind mode x y)
  | .scopeEnd _ => some .endScope
  | .pure .. | .call .. | .bind .. | .closure .. | .invoke .. | .make .. | .intrinsic .. | .enter _ | .leave _ => none

/-- The dynamic semantics uses the old register values for both addresses.
A failing bounds check or arithmetic operation cannot commit a write. -/
def Action.eval (m : Memory) : Action → Except Trap Memory
  | .copy src dst =>
    if m.inBounds src then
      if m.inBounds dst then .ok (m.write dst (m.value (src.address m.reg)))
      else .error (.bounds dst)
    else .error (.bounds src)
  | .literal dst n => .ok (m.write (temp dst) n)
  | .binary dst kind mode x y =>
    match kind.eval mode (m.reg x) (m.reg y) with
    | .ok n => .ok (m.write (temp dst) n)
    | .error reason => .error reason
  | .endScope => .ok m

/-- Declarative type derivations for payload operations. -/
inductive Action.Typed (b : Body) : Action → Prop where
  /-- The addresses have a common scalar representation. -/
  | copy {src dst t} :
      b.typeOf src = some t → b.typeOf dst = some t → t.bits = true →
      Typed b (.copy src dst)
  /-- The literal lies in the destination type. -/
  | literal {dst n t} :
      b.typeOf (temp dst) = some t → t.fits n → Typed b (.literal dst n)
  /-- Both operands are words. The result type follows from the operation. -/
  | binary {dst x y mode} {kind : Binary} :
      b.typeOf (temp x) = some (.int false 64) → b.typeOf (temp y) = some (.int false 64) →
      b.typeOf (temp dst) = some kind.output → Typed b (.binary dst kind mode x y)
  /-- No scalar payload is observed at the end of a scope. -/
  | endScope : Typed b .endScope

/-- Restrict transfers to scalar payloads. Ordinary operand checks still
determine whether the source and destination agree and the arity is right. -/
def Body.scalarOp (b : Body) : Op → Bool
  | .read _ site => (b.typeOf site.place).any Ty.bits
  | .fill dst _ => (b.typeOf dst).any Ty.bits
  | .pure .. | .scopeEnd _ => true
  | .call .. | .bind .. | .closure .. | .invoke .. | .make .. | .intrinsic .. | .enter _ | .leave _ => false

/-- Closed fragment for concrete execution. All used payloads and the
normal result are scalars. Aggregates may supply scalar fields or elements. -/
def Body.scalarBody (b : Body) : Bool :=
  (b.types[b.result]?).any Ty.bits && b.errors.isEmpty &&
    b.blocks.all fun block => block.ops.all b.scalarOp

variable {b : Body} {op : Op} {m out : Memory} {a : Action}

private theorem literal_fits {n : Nat} {t : Ty}
    (ok : b.scalarOK t (.bits n) [] = true) : t.fits n := by
  simp only [Body.scalarOK] at ok
  split at ok <;> first | contradiction | simpa [Ty.fits] using ok

/-- Every typed scalar instruction decodes and has a payload derivation. -/
theorem decode_action (typed : b.opOK op = true) (scalar : b.scalarOp op = true) :
    ∃ action, op.action = some action ∧ action.Typed b := by
  cases op with
  | read dst site =>
    simp only [Body.opOK, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at typed
    obtain ⟨t, source, _, dest⟩ := typed
    have bits : t.bits = true := by simpa [Body.scalarOp, source] using scalar
    exact ⟨_, rfl, .copy source dest bits⟩
  | fill dst src =>
    simp only [Body.opOK, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at typed
    obtain ⟨t, dest, _, source⟩ := typed
    have bits : t.bits = true := by simpa [Body.scalarOp, dest] using scalar
    exact ⟨_, rfl, .copy source dest bits⟩
  | scopeEnd => exact ⟨_, rfl, .endScope⟩
  | pure dst kind args mode =>
    simp only [Body.opOK, Option.any_eq_true] at typed
    obtain ⟨t, dest, checked⟩ := typed
    unfold Body.scalarOK at checked
    split at checked
    · exact ⟨_, rfl, .literal dest (literal_fits (b := b) checked)⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨⟨rfl, x⟩, y⟩ := checked
      exact ⟨_, rfl, .binary x y dest⟩
    all_goals contradiction
  | call | make | intrinsic | bind | enter | leave | closure | invoke => contradiction

/-- A normal step preserves the entire payload typing invariant, even
for aliases of a destination through other index registers. -/
theorem Action.preservation (typed : a.Typed b) (valid : m.Typed b)
    (ok : a.eval m = .ok out) : out.Typed b ∧ out.length = m.length := by
  cases typed with
  | copy src dst bits =>
    simp only [eval] at ok
    split at ok
    · split at ok
      · cases ok
        exact ⟨valid.write dst (valid _ _ src bits m.reg), rfl⟩
      · contradiction
    · contradiction
  | literal dst fits =>
    cases ok
    exact ⟨valid.write dst fits, rfl⟩
  | @binary dst x y mode kind tx ty result =>
    have left : m.reg x < modulus := valid _ _ tx rfl m.reg
    have right : m.reg y < modulus := valid _ _ ty rfl m.reg
    simp only [eval] at ok
    split at ok
    · rename_i n value
      cases ok
      exact ⟨valid.write result (Binary.fits left right value), rfl⟩
    · contradiction
  | endScope =>
    cases ok
    exact ⟨valid, rfl⟩

/-- Every executed copy checks both endpoints. -/
theorem copy_bounds {src dst : Place} (ok : (Action.copy src dst).eval m = .ok out) :
    m.inBounds src = true ∧ m.inBounds dst = true ∧
      out.value (dst.address m.reg) = m.value (src.address m.reg) := by
  simp only [Action.eval] at ok
  split at ok
  · rename_i srcOK
    split at ok
    · rename_i dstOK
      cases ok
      exact ⟨srcOK, dstOK, Memory.write_here ..⟩
    · contradiction
  · contradiction

end Blood.Compiler
