import Blood.Compiler.BIR.Wire.Layout

namespace Blood.Compiler.BIR.Wire
open Codec

/-- Executable successors, omitting the synthetic edge for an exit. -/
def Terminator.targets : Terminator → List (Id .block)
  | .jump dst => [dst]
  | .branch _ yes no _ => [yes, no]
  | .switch _ _ cases other => other :: cases.map Prod.snd
  | .ret .. | .trap .. | .interrupt .. => []

namespace Layout.Tables

variable {t : Tables} {term : Terminator} {result : Option Use} {dst : Id .block}

theorem exit_target (ok : t.exitUse result term = true) (mem : dst ∈ term.targets) :
    dst.index < t.blocks := by
  cases term <;> simp [Terminator.targets, exitUse, label, List.all_eq_true] at ok mem
  · exact mem ▸ ok.2
  · rcases mem with rfl | rfl
    · exact ok.1.2
    · exact ok.2
  · rcases mem with rfl | ⟨v, found⟩
    · exact ok.1.2
    · exact ok.2 v dst found

/-- Size of all uncompressed initialization rows. -/
def entries (bs : List BlockState) := (bs.map fun row => (expand row.entry).length).sum

theorem total_entries {code : List Block} {rows : List BlockState}
    (ok : aligned t.countedBlock code rows = true) :
    entries rows = t.slots * code.length := by
  induction code generalizing rows with
  | nil => cases rows <;> first | rfl | contradiction
  | cons b bs ih =>
    cases rows with
    | nil => contradiction
    | cons r rows =>
      simp only [aligned, countedBlock, Bool.and_eq_true, beq_iff_eq] at ok
      change (expand r.entry).length + entries rows = _
      rw [expand_length, ok.1.1.1.1, ih ok.2, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem capped (ok : t.valid = true) : entries t.func.counted.blocks ≤ maxBytes := by
  simp only [valid, Bool.and_eq_true, counts, decide_eq_true_eq] at ok
  rw [total_entries ok.1.1.2.2]
  exact ok.1.1.2.1.2

end Layout.Tables

namespace Checked
open Layout

variable {abi : ABI} {bytes : Bytes} (c : Checked abi bytes)
  {f : Function} {b : Block} {ins : Instruction} {p q r : Nat}

/-- A valid definition has the same ordinal in its frame and is a
callee in the enclosing reference table. -/
theorem function_at {ref : Id .reference} (get : c.program.definitions[p]? = some ref) :
    ∃ f sym, c.program.functions[p]? = some f ∧ f.header.ref = ref ∧
      c.program.refs[ref.index]? = some (.callee sym) ∧ (Tables.mk c.program f).valid = true := by
  have valid := c.layout
  simp only [Layout.valid, Bool.and_eq_true] at valid
  obtain ⟨f, hit, ok⟩ := aligned_get valid.2 get
  simp only [body, Bool.and_eq_true, beq_iff_eq] at ok
  have callee := ok.1.2
  split at callee
  · rename_i symbol eq
    exact ⟨f, symbol, hit, ok.1.1, eq, ok.2⟩
  · contradiction

/-- The entry is defined, even for a library envelope. -/
theorem entry :
    ∃ f, f ∈ c.program.functions ∧ f.header.ref = c.program.entry ∧
      (Tables.mk c.program f).valid = true := by
  have valid := c.layout
  simp only [Layout.valid, Bool.and_eq_true, List.contains_iff_mem] at valid
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp valid.1.2
  obtain ⟨f, _, hit, eq, _, checked⟩ := c.function_at atIndex
  exact ⟨f, List.mem_of_getElem? hit, eq, checked⟩

/-- Exact frame, exit and counted ownership data for a block. -/
theorem block_at (fn : (Tables.mk c.program f).valid = true) (get : f.code.blocks[q]? = some b) :
    b.id.index = q ∧
    (∃ effects, f.frames.blocks[q]? = some effects ∧
      (Tables.mk c.program f).blockFrame b effects = true) ∧
    (∃ row, f.counted.blocks[q]? = some row ∧
      (expand row.entry).length = f.code.slots.length ∧ row.insts.length = b.insts.length ∧
      ∀ inst ∈ row.insts, (Tables.mk c.program f).liveness inst = true) := by
  simp only [Tables.valid, Bool.and_eq_true] at fn
  have numberedBlock := numbered_get fn.1.1.1.2 get
  exact ⟨eq_of_beq numberedBlock, aligned_get fn.2 get,
    Tables.counts_get fn.1.1.2 get⟩

/-- No reachable edge can refer to a missing block or the wrong label. -/
theorem successor {dst : Id .block} (fn : (Tables.mk c.program f).valid = true)
    (get : f.code.blocks[q]? = some b) (jump : dst ∈ b.term.targets) :
    ∃ target, f.code.blocks[dst.index]? = some target ∧ target.id.index = dst.index := by
  obtain ⟨effects, _, checked⟩ := (c.block_at fn get).2.1
  simp only [Tables.blockFrame, Bool.and_eq_true] at checked
  have hit : dst.index < f.code.blocks.length := Tables.exit_target checked.1.1.2 jump
  exact ⟨_, List.getElem?_eq_getElem hit, (c.block_at fn (List.getElem?_eq_getElem hit)).1⟩

/-- The witness and the operation have exactly the same executable
operands, even when both would independently be in bounds. -/
theorem instruction_at (fn : (Tables.mk c.program f).valid = true)
    (block : f.code.blocks[q]? = some b) (get : b.insts[r]? = some ins) :
    (Tables.mk c.program f).operands ins.op = true ∧
    (∀ e, ins.ownership = some e → e.witness = some ins.op) ∧
    (ins.ownership = none → ins.op.bare = true) := by
  obtain ⟨effects, _, checked⟩ := (c.block_at fn block).2.1
  simp only [Tables.blockFrame, Bool.and_eq_true] at checked
  obtain ⟨_, _, around⟩ := aligned_get checked.1.1.1 get
  simp only [Tables.around, Bool.and_eq_true] at around
  have ok := around.1.1
  have both := (Bool.and_eq_true _ _).mp ok
  refine ⟨both.1, fun e h => (Tables.agreement ok h).1, ?_⟩
  intro absent
  simpa only [Tables.consistent, absent, Bool.and_eq_true, both.1, true_and] using ok

end Checked
end Blood.Compiler.BIR.Wire
