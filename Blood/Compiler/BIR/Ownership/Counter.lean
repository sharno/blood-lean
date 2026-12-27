import Blood.Compiler.BIR.Ownership.Countdown

namespace Blood.Compiler.BIR.Ownership.Countdown
open Wire (Id Operation)
open Wire.Codec (Word)

/-- Words in memory before the branch. All operations between the
two loads are register operations. -/
abbrev Memory := Wire.Place → Option Word

/-- The comparison produces 0 or 1 as the branch operand. -/
abbrev Registers := Reg → Option Word

/-- One register definition. -/
def put (regs : Registers) (dst : Reg) (value : Word) : Registers :=
  fun i => if i = dst then some value else regs i

/-- Only the pure register and memory-read operations in the countdown
rule. A no-wrap subtraction with underflow has no transition. -/
def eval (mem : Memory) (regs : Registers) : Operation → Option Registers
  | .const dst (.scalar .u64 v) => some (put regs dst v)
  | .load dst p => (mem p).map (put regs dst)
  | .binary dst _ .gt x y => do
    let a ← regs x
    let b ← regs y
    return put regs dst (if a > b then 1 else 0)
  | .binary dst _ .subNoWrap x y => do
    let a ← regs x
    let b ← regs y
    guard (b ≤ a)
    return put regs dst ⟨a.val - b.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩
  | .const .. | .binary .. | .copy .. | .take .. | .store .. | .drop .. | .contractEnd |
    .unwindBegin .. | .unwindEnd .. | .make .. | .checkBounds .. | .strConst .. |
    .strLen .. | .strSlice .. | .sliceLen .. | .call .. => none

/-- Concrete control from the predecessor into the target. -/
def selected (regs : Registers) (target : Id .block) : Wire.Terminator → Bool
  | .branch r yes no _ => regs r == some 1 && target == yes || regs r == some 0 && target == no
  | .jump dst => target == dst
  | .ret .. | .interrupt .. | .switch .. | .trap .. => false

variable {p : Wire.Place} {flag x one dst : Reg} {ops : List Operation} {mem : Memory}
  {regs mid out : Registers} {v : Word} {target : Id .block} {prev : Wire.Block}
  {ty : Id .type}

/-- A taken true branch witnesses a positive word in the tested place. -/
theorem positive (ok : tests p flag ops = true) (ran : ops.foldlM (eval mem) regs = some mid)
    (yes : mid flag = some 1) : ∃ value, mem p = some value ∧ 0 < value.val := by
  unfold tests at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨z, address⟩, rfl⟩, rfl⟩, rfl⟩, diff⟩ := ok
  rw [address] at ran
  simp only [List.foldlM_cons, List.foldlM_nil, eval, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def] at ran
  cases found : mem p with
  | none => simp [found] at ran
  | some value =>
    simp only [found, Option.map_some, Option.bind_some, put, Ne.symm diff, ↓reduceIte] at ran
    cases ran
    simp only [put, ↓reduceIte, Option.some.injEq] at yes
    split at yes
    · next gt =>
        refine ⟨value, rfl, ?_⟩
        rw [← z]
        exact gt
    · contradiction

theorem taken (guarded : guards target p prev = true)
    (test : (tail prev).foldlM (eval mem) regs = some mid)
    (edge : selected mid target prev.term = true) :
    ∃ value, mem p = some value ∧ 0 < value.val := by
  unfold guards at guarded
  split at guarded <;> try contradiction
  next flag a b w h =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at guarded
    obtain ⟨⟨rfl, diff⟩, ok⟩ := guarded
    simp [h, selected, Ne.symm diff] at edge
    exact positive ok test edge

/-- On reloading that same place, the two operands of the no-wrap
subtraction are the positive input and exactly one. -/
theorem reload (ok : operands x one ops = some p)
    (found : mem p = some v) (ran : ops.foldlM (eval mem) mid = some out) :
    out x = some v ∧ out one = some 1 := by
  unfold operands at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  next h =>
    cases ok
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨c, rfl⟩, rfl⟩, diff⟩, _⟩ := h
    simp only [List.foldlM_cons, List.foldlM_nil, eval, found, Option.bind_eq_bind,
      Option.bind_some, Option.map_some, Option.pure_def] at ran
    cases ran
    exact ⟨by simp [put], by simp [put, Ne.symm diff, Fin.ext (show _ = (1 : Word).val from c)]⟩

/-- Every individual transition into the loop body, regardless of
iteration count or initial register contents, permits the unchecked
operation and yields the exact mathematical predecessor. -/
theorem subtract {b : Wire.Block} {i : Nat} {blocks : List Wire.Block}
    {instr : Wire.Instruction} (ok : decrement blocks b i x one = true)
    (physical : instr.op = .binary dst ty .subNoWrap x one)
    (member : prev ∈ blocks) (edge : b.id ∈ prev.term.targets)
    (test : (tail prev).foldlM (eval mem) regs = some mid)
    (choice : selected mid b.id prev.term = true)
    (before : ((b.insts.take i).map Wire.Instruction.op).foldlM (eval mem) mid = some out) :
    ∃ input : Word, 0 < input.val ∧ out x = some input ∧ out one = some 1 ∧
      ∃ final result, eval mem out instr.op = some final ∧ final dst = some result ∧
        result.val + 1 = input.val := by
  simp only [decrement, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at ok
  obtain ⟨⟨rfl, _⟩, p, first, all⟩ := ok
  have check := List.all_eq_true.mp all _ member
  simp [edge] at check
  obtain ⟨input, found, pos⟩ := taken check test choice
  obtain ⟨left, right⟩ := reload first found before
  have safe : (1 : Word) ≤ input := Nat.succ_le_of_lt pos
  refine ⟨input, pos, left, right, ?_⟩
  simp only [physical, eval, left, right, Option.bind_eq_bind, Option.bind_some, guard, safe,
    ↓reduceIte, Option.pure_def]
  refine ⟨_, ⟨input.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) input.isLt⟩,
    rfl, ?_, Nat.sub_add_cancel pos⟩
  simp [put]

end Blood.Compiler.BIR.Ownership.Countdown
