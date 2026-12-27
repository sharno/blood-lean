import Blood.Compiler.BIR.Ownership.Counter
import Blood.Compiler.BIR.Ownership.Owners

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)
variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}

/-- A non-entry block cannot be reached without taking one of its
incoming edges. The witness includes the earlier store and trace,
including the last visit through a loop. -/
theorem Run.previous (run : Run p trace pc i s) (ne : pc ≠ 0) :
    ∃ j prev earlier before target,
      p.storage.fn.code.blocks[j]? = some prev ∧
      Run p earlier j prev.insts.length before ∧ earlier <+: trace ∧
      target ∈ prev.term.targets ∧ target.index = pc := by
  induction run with
  | entry => contradiction
  | instruction _ _ _ _ _ ih =>
    obtain ⟨j, prev, earlier, before, target, raw, ran, initial, edge⟩ := ih ne
    exact ⟨j, prev, earlier, before, target, raw, ran, initial.trans (List.prefix_append ..), edge⟩
  | transfer previous found _ edge =>
    exact ⟨_, _, _, _, _, found, previous, List.prefix_refl _, edge, rfl⟩

open Countdown (Memory Registers Reg eval selected tail)
open Wire.Codec (Word)

/-- Every arithmetic operation whose lift needs a proof is a guarded
decrement. For each actual predecessor, executing its test and continuing
along this edge gives the exact difference in the physical result
register. The checked word operations have their own runtime guards. -/
theorem Linked.arithmetic (v : Linked bytes graph duty)
    {dst x y : Reg} {ty : Wire.Id .type} {op : Wire.Binary} {mode : Overflow} {arith : Arithmetic}
    (run : Run v.program trace pc i s) (found : v.program.storage.fn.code.blocks[pc]? = some b)
    (hit : b.insts[i]? = some ins) (inst : ins.op = .binary dst ty op x y)
    (lift : wordOp mode op = some arith) (need : arith.guard = .required) :
    op = .subNoWrap ∧ pc ≠ 0 ∧ i = 2 ∧
    (∃ j prev earlier before, v.program.storage.fn.code.blocks[j]? = some prev ∧
      Run v.program earlier j prev.insts.length before ∧ earlier <+: trace ∧
      b.id ∈ prev.term.targets) ∧
    ∀ prev ∈ v.program.storage.fn.code.blocks, b.id ∈ prev.term.targets →
    ∀ (mem : Memory) (regs mid out : Registers),
      (tail prev).foldlM (eval mem) regs = some mid →
      selected mid b.id prev.term = true →
      ((b.insts.take i).map Wire.Instruction.op).foldlM (eval mem) mid = some out →
      ∃ input : Word, 0 < input.val ∧ out x = some input ∧ out y = some 1 ∧
        ∃ final result, eval mem out ins.op = some final ∧ final dst = some result ∧
          result.val + 1 = input.val := by
  obtain ⟨rfl, valid⟩ := Countdown.guarded (Storage.guarded v.layout)
    (List.mem_of_getElem? found) hit inst lift need
  have pos := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1)
  have ne : pc ≠ 0 := (v.block found).1 ▸ bne_iff_ne.mp pos.2
  refine ⟨rfl, ne, eq_of_beq pos.1, ?_, ?_⟩
  · obtain ⟨j, prev, earlier, before, target, raw, ran, initial, edge, label⟩ := run.previous ne
    have same : target = b.id :=
      congrArg Wire.Id.mk (Fin.ext (label.trans (v.block found).1.symm))
    exact ⟨j, prev, earlier, before, raw, ran, initial, same ▸ edge⟩
  intro prev member edge mem regs mid out prior taken step
  exact Countdown.subtract valid inst member edge prior taken step

end Blood.Compiler.BIR.Ownership
