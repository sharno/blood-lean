import Blood.Compiler.BIR.Ownership.Storage

namespace Blood.Compiler.BIR.Ownership

namespace Bounds

/-- A full-string slice reads the same place twice, with no intervening
store. The first load supplies the length and the second the view. Keep
these operands distinct until the actual slice reads them. -/
def whole (src lo hi : Wire.Id .reg) : List Wire.Operation → Bool
  | .load s p :: .strLen h a :: .load b q :: .const l (.scalar .u64 zero) :: _ =>
    s == src && h == hi && a == b && l == lo && zero.val == 0 && p == q &&
    p.steps.all Wire.Projection.structural && b != lo && hi != lo && src != lo && src != hi
  | _ => false

/-- Only the full-string lowering can dispense with the runtime test. -/
def allowed (seen : List Wire.Operation) (src lo hi : Wire.Id .reg) : Wire.Bounds → Bool
  | .checked => true
  | .proved => whole src lo hi seen
  | .indexMax _ => false

/-- Data needed to justify a byte-range proof. Text is represented by
its actual bytes, without an assumption about character lengths. -/
inductive Value where
  /-- Bytes of either owned or borrowed text. -/
  | text (data : List UInt8)
  /-- A word in a bounds register. -/
  | word (n : Nat)
deriving DecidableEq

/-- Partial maps permit unrelated registers to be uninitialized. -/
abbrev Registers := Wire.Id .reg → Option Value

/-- Overwriting a register destroys its previous contents. -/
def put (regs : Registers) (dst : Wire.Id .reg) (v : Value) : Registers :=
  fun r => if r = dst then some v else regs r

/-- Normal execution of the four operations used in the bounds proof.
A missing input or a length that cannot be represented has no result. -/
def eval (memory : Wire.Place → Option (List UInt8)) (regs : Registers) :
    Wire.Operation → Option Registers
  | .const r (.scalar .u64 n) => some (put regs r (.word n.val))
  | .load r p => (memory p).map fun bytes => put regs r (.text bytes)
  | .strLen r s => do
    let .text bytes ← regs s | none
    guard (bytes.length < 2^64)
    return put regs r (.word bytes.length)
  | .const .. | .copy .. | .binary .. | .contractEnd | .unwindBegin _ | .unwindEnd _ |
    .make .. | .store .. | .drop _ | .take .. | .checkBounds .. | .strConst .. |
    .strSlice .. | .sliceLen .. | .call .. => none

variable {src lo hi : Wire.Id .reg} {seen : List Wire.Operation} {regs out : Registers}
  {memory : Wire.Place → Option (List UInt8)}

/-- Every omitted test sees exactly the entire byte string, independent
of the initial registers or the contents of the borrowed slot. -/
theorem endpoints (ok : allowed seen src lo hi .proved = true)
    (ran : ((seen.take 4).reverse.foldlM (eval memory) regs) = some out) :
    ∃ bytes, out src = some (.text bytes) ∧ out lo = some (.word 0) ∧
      out hi = some (.word bytes.length) ∧ bytes.length < 2^64 := by
  simp only [allowed, whole] at ok
  split at ok <;> try contradiction
  rename_i s p h a b q l zero prior
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, z⟩, rfl⟩, _⟩, al⟩, hl⟩, sl⟩, sh⟩ := ok
  simp only [List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.foldlM_cons, List.foldlM_nil, eval,
    Option.bind_eq_bind, Option.bind_some] at ran
  cases fetched : memory p with
  | none => simp [fetched] at ran
  | some data =>
    simp only [fetched, Option.map_some, Option.bind_some, put, ↓reduceIte, guard] at ran
    split at ran <;> try contradiction
    rename_i size
    cases ran
    exact ⟨data, by simp [put], by simp [put, Ne.symm sl, Ne.symm hl, Ne.symm al, z],
      by simp [put, Ne.symm sh], size⟩

end Bounds

end Blood.Compiler.BIR.Ownership
