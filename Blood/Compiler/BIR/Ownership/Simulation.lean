import Blood.Compiler.BIR.Ownership.Run

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)

variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}
variable {frame : Storage}

/-- Physical position mapped to the preceding primitive steps. -/
def Code.prior (c : Code) (s : Storage) (i : Nat) : List Op :=
  (c.actions.take i).flatMap (Action.steps s)

@[simp] theorem Code.beginning : c.prior frame 0 = [] := by simp [Code.prior]

@[simp] theorem Code.complete :
    c.prior frame c.actions.length = (c.expand frame).ops := by
  simp [Code.prior, Code.expand]

theorem Code.succ (hit : c.actions[i]? = some a) :
    c.prior frame (i+1) = c.prior frame i ++ a.steps frame := by
  obtain ⟨lt, atIndex⟩ := List.getElem?_eq_some_iff.mp hit
  simp [Code.prior, List.take_succ_eq_append_getElem lt, atIndex]

theorem Code.part (hit : c.actions[i]? = some a) :
    ∃ later, (c.expand frame).ops = c.prior frame i ++ a.steps frame ++ later := by
  refine ⟨(c.actions.drop (i+1)).flatMap (Action.steps frame), ?_⟩
  rw [← Code.succ hit]
  simp [Code.expand, Code.prior, ← List.flatMap_append]

/-- The two program counters can differ after a string drop, but the
entire store, consumption history and sequence of effects agree. -/
def Simulates (p : Program) (trace : List Op) (pc i : Nat) (s : State) : Prop :=
  ∃ b c, p.storage.fn.code.blocks[pc]? = some b ∧ p.code[pc]? = some c ∧
    i ≤ b.insts.length ∧ Reached p.subject trace pc (c.prior p.storage i).length s

variable (v : Linked bytes graph duty)

theorem Linked.start (before : Reached v.program.subject trace pc 0 s) :
    Simulates v.program trace pc 0 s := by
  obtain ⟨blk, found, _⟩ := (v.verified.sound before).progress
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  simp only [Program.subject, Subject.body, Storage.body, List.length_map] at lt
  rw [← (mapped v.lifted).1] at lt
  have raw := List.getElem?_eq_getElem lt
  obtain ⟨_, c, code, _, _⟩ := v.block raw
  exact ⟨_, c, raw, code, Nat.zero_le _, by simpa⟩

/-- A decoded physical operation can always finish. Each intermediate
cut also enjoys the single-machine invariant, by the segment theorem. -/
theorem Linked.step (before : Reached v.program.subject trace pc
      (c.prior v.program.storage i).length s)
    (found : v.program.subject.body.blocks[pc]? = some (c.expand v.program.storage))
    (hit : c.actions[i]? = some a) :
    ∃ t, a.perform v.program.storage s = some t ∧
      Reached v.program.subject (trace ++ a.steps v.program.storage) pc
        (c.prior v.program.storage (i+1)).length t := by
  obtain ⟨_, part⟩ := Code.part (frame := v.program.storage) hit
  rw [Code.succ hit]
  exact segment v.verified before found part

/-- Every actual finite execution prefix refines the checked machine.
A branch can only be taken at the physical end of a real block. -/
theorem Linked.simulates (run : Run v.program trace pc i s) :
    Simulates v.program trace pc i s := by
  induction run with
  | entry => exact v.start .start
  | instruction _ found hit read did ih =>
    obtain ⟨_, _, raw, code, _, before⟩ := ih
    cases raw.symm.trans found
    obtain ⟨_, _, atPC, ok, expanded⟩ := v.block raw
    cases atPC.symm.trans code
    obtain ⟨_, action, read'⟩ := ok.atIndex hit
    cases read'.symm.trans read
    obtain ⟨_, exec, next⟩ := v.step before expanded action
    cases exec.symm.trans did
    exact ⟨_, _, raw, code, (List.getElem?_eq_some_iff.mp hit).choose, next⟩
  | transfer _ found enabled edge ih =>
    obtain ⟨_, _, raw, code, _, before⟩ := ih
    cases raw.symm.trans found
    obtain ⟨_, _, atPC, ok, expanded⟩ := v.block raw
    cases atPC.symm.trans code
    rw [ok.length, Code.complete] at before
    obtain ⟨same, all, _⟩ := transfer (s := _) ok.control
    exact v.start (.branch before expanded (same.symm.trans enabled) (all _ edge))

/-- Source and binary use exactly the same read, change and origin
claims. None of these fields enters the physical execution relation. -/
theorem Linked.effects :
    v.program.subject.body.reads = graph.reads ∧ v.program.subject.body.changes = graph.changes ∧
    v.program.subject.body.origins = graph.origins := by
  simp [Program.subject, Subject.body, Storage.body, v.assertions, claims]

end Blood.Compiler.BIR.Ownership
