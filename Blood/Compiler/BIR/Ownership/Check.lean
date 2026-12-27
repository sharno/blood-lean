import Blood.Compiler.BIR.Ownership.Representation

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)

/-- The physical function, its decoded ownership actions and the external
claims against which they will be checked. -/
structure Program where
  /-- Slot and register namespaces. -/
  storage : Storage
  /-- Lifted control flow in ordinal order. -/
  code : List Code
  /-- The effect and lender assertions. -/
  spec : Claims

/-- The unified ownership machine sees all the physical destructions. -/
def Program.subject (p : Program) : Subject := .plain (p.storage.body p.code p.spec)

/-- A correspondence to the exact bytes and the external graph. -/
structure Linked (bytes : Bytes) (graph : Body) (duty : Duties) where
  /-- Complete versioned BIR, with all cross-table checks. -/
  wire : Wire.Checked .library bytes
  /-- Program reconstructed from that BIR. -/
  program : Program
  /-- The selected function is the only function. -/
  singleton : wire.program.functions = [program.storage.fn]
  /-- All type, register, slot and frame restrictions were checked. -/
  layout : Storage.read wire.program program.storage.fn = some program.storage
  /-- No unchecked control flow or unmatched physical instructions. -/
  lifted : program.storage.fn.code.blocks.mapM program.storage.block = some program.code
  /-- The source assertions were used verbatim. -/
  assertions : program.spec = claims graph
  /-- Even the separate graph must have valid operands and effects. -/
  typed : graph.typed = true
  /-- Compare only after reconstructing all operations independently. -/
  aligned : corresponds program.storage program.code graph = true
  /-- A single certificate for every path, including finite prefixes. -/
  verified : Compiler.Ownership.Verified program.subject duty
  /-- Occupied registers and slots agree with their physical roles. -/
  roles : Representation.Valid program.storage program.subject duty

/-- Accept exactly one library function and run the executable checks.
The budget bounds invariant search, never the execution theorem. -/
def link (bytes : Bytes) (b : Body) (duty : Duties) (budget : Nat) :
    Option (Linked bytes b duty) := do
  let wire ← Wire.check .library bytes
  match single : wire.program.functions with
  | [fn] =>
    match layout : Storage.read wire.program fn with
    | some storage =>
      match lift : fn.code.blocks.mapM storage.block with
      | some code =>
        if typed : b.typed then
          if agrees : corresponds storage code b then
            let p : Program := ⟨storage, code, claims b⟩
            let v ← Compiler.Ownership.verify p.subject duty budget
            let roles ← Representation.certify storage v
            have same := (Storage.original layout).1
            return ⟨wire, p, by change _ = [storage.fn]; rw [same, single],
              by change Storage.read _ storage.fn = _; rw [same]; exact layout,
              by change storage.fn.code.blocks.mapM _ = _; rw [same]; exact lift,
              rfl, typed, agrees, v, roles⟩
          else none
        else none
      | none => none
    | none => none
  | [] | _ :: _ :: _ => none

variable {bytes : Bytes} {graph : Body} {duty : Duties} (v : Linked bytes graph duty)
  {pc i : Nat} {b : Wire.Block} {ins : Wire.Instruction}

theorem Linked.exact : bytes = (Wire.envelope .library).pack v.wire.program :=
  (Wire.exact_bytes v.wire.parsed).2

theorem Linked.entry :
    v.program.storage.fn.header.ref = v.wire.program.entry ∧
      (Wire.Layout.Tables.mk v.wire.program v.program.storage.fn).valid = true := by
  obtain ⟨f, mem, entry, valid⟩ := v.wire.entry
  rw [v.singleton, List.mem_singleton] at mem
  subst f
  exact ⟨entry, valid⟩

/-- No illegal jump to a missing block or a label with a different ordinal. -/
theorem Linked.target (found : v.program.storage.fn.code.blocks[pc]? = some b)
    {j : Wire.Id .block} (edge : j ∈ b.term.targets) :
    ∃ target, v.program.storage.fn.code.blocks[j.index]? = some target ∧ target.id.index = j.index :=
  v.wire.successor v.entry.2 found edge

/-- Recover a lifted block, its label and its exact place in the expanded graph. -/
theorem Linked.block (found : v.program.storage.fn.code.blocks[pc]? = some b) :
    b.id.index = pc ∧ ∃ c, v.program.code[pc]? = some c ∧ Matches v.program.storage b c ∧
      v.program.subject.body.blocks[pc]? = some (c.expand v.program.storage) := by
  have numbered := (v.wire.block_at v.entry.2 found).1
  obtain ⟨length, atIndex⟩ := mapped v.lifted
  have valid := (List.getElem?_eq_some_iff.mp found).choose
  rw [length] at valid
  have hit := List.getElem?_eq_getElem valid
  refine ⟨numbered, _, hit, Storage.matches ?_, ?_⟩
  · simpa only [found, Option.bind_some, hit] using atIndex pc
  · simp only [Program.subject, Subject.body, Storage.body, List.getElem?_map, hit, Option.map_some]

/-- The machine step is for the executable operands in the original
instruction. An ownership annotation cannot silently redirect them. -/
theorem Linked.instruction (found : v.program.storage.fn.code.blocks[pc]? = some b)
    (hit : b.insts[i]? = some ins) :
    (∀ e, ins.ownership = some e → e.witness = some ins.op) ∧
      ∃ c a, v.program.code[pc]? = some c ∧ c.actions[i]? = some a ∧
        v.program.storage.instruction (history b i) ins = some a := by
  obtain ⟨_, c, atPC, ok, _⟩ := v.block found
  obtain ⟨a, act, same⟩ := ok.atIndex hit
  exact ⟨(v.wire.instruction_at v.entry.2 found hit).2.1, c, a, atPC, act, same⟩

end Blood.Compiler.BIR.Ownership
