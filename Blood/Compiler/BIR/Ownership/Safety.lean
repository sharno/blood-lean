import Blood.Compiler.BIR.Ownership.Simulation

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)

variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}

/-- The complete alternatives at a physical instruction boundary. -/
inductive Progress (p : Program) (duty : Duties) (trace : List Op) (pc i : Nat)
    (s : State) (b : Wire.Block) : Prop where
  /-- A real instruction executes with the promised operands and can
  finish, even when a replacing store performs three ownership steps. -/
  | instruction {ins : Wire.Instruction} {a : Action} {t : State} (hit : b.insts[i]? = some ins)
      (witness : ∀ e, ins.ownership = some e → e.witness = some ins.op)
      (read : p.storage.instruction (history b i) ins = some a)
      (exec : a.perform p.storage s = some t)
      (after : Run p (trace ++ a.steps p.storage) pc (i+1) t) :
      Progress p duty trace pc i s b
  /-- Every physical branch target leads to another real block. -/
  | transfer (endAt : i = b.insts.length) (enabled : ready s b.term = true)
      (targets : b.term.targets ≠ [])
      (next : ∀ j ∈ b.term.targets, Run p trace j.index 0 s ∧
        ∃ dst, p.storage.fn.code.blocks[j.index]? = some dst ∧ dst.id.index = j.index) :
      Progress p duty trace pc i s b
  /-- The actual outgoing register meets every structured-exit obligation. -/
  | returned {r : Wire.Id .reg} {origin : Option (Wire.Id .origin)}
      (endAt : i = b.insts.length) (ret : b.term = .ret r origin)
      (result : Discharged p.subject duty (.ret r.index) r.index .success s) :
      Progress p duty trace pc i s b

/-- Successful lifting excludes hidden exits. Every supported wire
terminator transfers control or returns the indicated physical register. -/
theorem control {frame : Storage} {raw : Wire.Terminator} {term : Term}
    (ok : frame.terminator raw = some term) :
    (∃ dst, dst ∈ raw.targets) ∨
      ∃ r origin, raw = .ret r origin ∧ term = .ret r.index := by
  cases raw with
  | jump j => exact .inl ⟨j, by simp [Wire.Terminator.targets]⟩
  | branch _ yes _ _ => exact .inl ⟨yes, by simp [Wire.Terminator.targets]⟩
  | ret r src =>
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, direct, result⟩ := Option.bind_eq_some_iff.mp more
    simp [Storage.reg] at direct
    obtain ⟨_, rfl⟩ := direct
    cases result
    exact .inr ⟨r, src, rfl, rfl⟩
  | trap | switch | interrupt => contradiction

variable (v : Linked bytes graph duty)

/-- Return or continue from the exact end of a physical block. -/
theorem Linked.dispatch (run : Run v.program trace pc b.insts.length s)
    (raw : v.program.storage.fn.code.blocks[pc]? = some b)
    (code : Matches v.program.storage b c)
    (expanded : v.program.subject.body.blocks[pc]? = some (c.expand v.program.storage))
    (before : Reached v.program.subject trace pc
      (c.prior v.program.storage b.insts.length).length s) :
    Progress v.program duty trace pc b.insts.length s b := by
  rw [code.length, Code.complete] at before
  obtain ⟨_, entered, done⟩ := (before.located v.verified).endBlock v.verified expanded
  rcases control code.control with ⟨dst, edge⟩ | ⟨r, origin, rawReturn, term⟩
  · have enabled := (Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp done).2).2
    have usable := (transfer (s := s) code.control).1.trans enabled
    exact .transfer rfl usable (List.ne_nil_of_mem edge)
      (fun j mem => ⟨.transfer run raw usable mem, v.target raw mem⟩)
  · exact .returned rfl rawReturn (v.verified.returned entered expanded done term).1

/-- Every physical instruction, including the intermediate cuts of
its expansion, is safe. The cut is chosen independently of evaluation. -/
theorem Linked.cut (run : Run v.program trace pc i s)
    (raw : v.program.storage.fn.code.blocks[pc]? = some b)
    (hit : b.insts[i]? = some ins)
    (read : v.program.storage.instruction (history b i) ins = some a)
    {xs ys : List Op} (part : a.steps v.program.storage = xs ++ ys) :
    ∃ t pos, xs.foldlM perform s = some t ∧
      Reached v.program.subject (trace ++ xs) pc pos t ∧
      Sound v.program.subject duty (trace ++ xs) pc pos t := by
  obtain ⟨_, _, found, atPC, _, before⟩ := v.simulates run
  cases found.symm.trans raw
  obtain ⟨_, _, current, ok, expanded⟩ := v.block found
  cases current.symm.trans atPC
  obtain ⟨_, action, same⟩ := ok.atIndex hit
  cases same.symm.trans read
  obtain ⟨later, split⟩ := Code.part (frame := v.program.storage) action
  rw [part, ← List.append_assoc, List.append_assoc _ ys later] at split
  obtain ⟨_, did, reached⟩ := segment v.verified before expanded split
  exact ⟨_, _, did, reached, v.verified.sound reached⟩

/-- Ownership soundness for all paths from the decoded library entry.
No fuel appears in either the semantics or the conclusion. -/
theorem Linked.sound (run : Run v.program trace pc i s) :
    ∃ b c, v.program.storage.fn.code.blocks[pc]? = some b ∧
      v.program.code[pc]? = some c ∧ b.id.index = pc ∧
      Sound v.program.subject duty trace pc (c.prior v.program.storage i).length s ∧
      Progress v.program duty trace pc i s b := by
  obtain ⟨b, c, found, code, bound, before⟩ := v.simulates run
  obtain ⟨label, _, current, matched, expanded⟩ := v.block found
  cases current.symm.trans code
  refine ⟨b, c, found, code, label, v.verified.sound before, ?_⟩
  rcases Nat.eq_or_lt_of_le bound with rfl | lt
  · exact v.dispatch run found matched expanded before
  · have hit := List.getElem?_eq_getElem lt
    obtain ⟨a, action, read⟩ := matched.atIndex hit
    obtain ⟨_, exec, _⟩ := v.step before expanded action
    exact .instruction hit (v.instruction found hit).1 read exec (.instruction run found hit read exec)

/-- Exits refer to the original return operand rather than a fresh
scratch register chosen during destructor expansion. -/
theorem Linked.returned (run : Run v.program trace pc b.insts.length s)
    (found : v.program.storage.fn.code.blocks[pc]? = some b)
    {r : Wire.Id .reg} {origin : Option (Wire.Id .origin)} (ret : b.term = .ret r origin) :
    Discharged v.program.subject duty (.ret r.index) r.index .success s := by
  obtain ⟨_, _, raw, _, _, _, progress⟩ := v.sound run
  cases raw.symm.trans found
  cases progress with
  | instruction hit => simp at hit
  | transfer _ _ targets => simp [ret, Wire.Terminator.targets] at targets
  | returned _ physical result =>
    cases physical.symm.trans ret
    exact result

/-- Active owners and loans agree with the decoded register table.
An invalidated register is no longer a usable value. -/
theorem Linked.represented (run : Run v.program trace pc i s) :
    fits v.program.storage v.program.subject s = true := by
  obtain ⟨_, _, _, _, _, ran⟩ := v.simulates run
  exact Representation.preserved v.verified v.roles ran

theorem Linked.owned (run : Run v.program trace pc i s)
    {r : Wire.Id .reg} {value : Cell Place}
    (mode : v.program.storage.mode r = some .owned)
    (hit : Store.fetch (temp r.index) s.store = some value) :
    ∃ token, value = .owner token := by
  apply Representation.owner (v.represented run) _ hit
  simp only [Storage.mode] at mode
  simp [Storage.role, temp, mode]

theorem Linked.borrowed (run : Run v.program trace pc i s)
    {r : Wire.Id .reg} {loan : Wire.Id .loan} {value : Cell Place}
    (mode : v.program.storage.mode r = some (.borrowed loan))
    (hit : Store.fetch (temp r.index) s.store = some value) :
    ∃ lender, value = .loan lender ∧
      Compiler.Ownership.Backed v.program.subject.body s.store lender := by
  have role : v.program.storage.role v.program.subject.body (temp r.index) = some .loan := by
    simp only [Storage.mode] at mode
    simp [Storage.role, temp, mode]
  obtain ⟨lender, rfl⟩ := Representation.borrowed (v.represented run) role hit
  obtain ⟨_, _, _, _, _, safe, _⟩ := v.sound run
  exact ⟨_, rfl, (safe.safe.fetch hit).source⟩

end Blood.Compiler.BIR.Ownership
