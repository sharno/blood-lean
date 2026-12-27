import Blood.Compiler.BIR.Ownership.Replace

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)
open Compiler.Ownership (accesses Backed Declared Grants)

variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}
variable (v : Linked bytes graph duty)

theorem Linked.signature :
    v.program.subject.body.binders = graph.binders ∧
      v.program.subject.body.result = graph.result ∧
      v.program.subject.body.types.take graph.types.length = graph.types := by
  have same := v.aligned
  simp only [corresponds, Bool.and_eq_true, beq_iff_eq] at same
  exact ⟨same.1.1.1.1.1.2.symm, same.1.1.2.symm, same.1.1.1.1.1.1.2⟩

/-- Every physical trace respects the original graph's read and
change claims for arbitrary caller paths and runtime indices. -/
theorem Linked.covered (run : Run v.program trace pc i s)
    (args : Arguments) (indices : Nat → Indices) (mode : Effect) :
    Covers (graph.claims args mode) (accesses graph args indices mode trace) := by
  obtain ⟨_, _, _, _, _, safe, _⟩ := v.sound run
  have ok := safe.covered args indices mode
  cases mode <;> simpa only [Body.claims, Body.table, accesses, v.signature.1, v.effects.1,
    v.effects.2.1] using ok

/-- A view returned by the bytecode has a live lender. Its precise
source and permission occur in the origin row of the external graph. -/
theorem Linked.view (run : Run v.program trace pc b.insts.length s)
    (found : v.program.storage.fn.code.blocks[pc]? = some b)
    {r : Wire.Id .reg} {origin : Option (Wire.Id .origin)} (ret : b.term = .ret r origin)
    {elem : Nat} (result : graph.types[graph.result]? = some (.view elem)) :
    ∃ lender, Store.fetch (temp r.index) s.store = some (.loan lender) ∧
      Backed v.program.subject.body s.store lender ∧
      Survives v.program.subject.body s.store lender ∧ Declared graph [] lender := by
  obtain ⟨binders, same, types⟩ := v.signature
  have valid := (List.getElem?_eq_some_iff.mp result).choose
  have ty : v.program.subject.body.types[v.program.subject.body.result]? = some (.view elem) := by
    rw [same, ← List.getElem?_take_of_lt valid, types]
    exact result
  obtain ⟨lender, hit, live, survives, declared⟩ := (v.returned run found ret).view ty
  refine ⟨lender, hit, live, survives, ?_⟩
  simpa only [Declared, Grants, binders, v.effects.2.2] using declared

/-- A physical owner drop cannot be mistaken for a no-op, a guarded
drop or destruction of another slot. Local views expire separately. -/
theorem Linked.dropped (run : Run v.program trace pc i s)
    (found : v.program.storage.fn.code.blocks[pc]? = some b) (hit : b.insts[i]? = some ins)
    {id : Wire.Id .slot} (op : ins.op = .drop id)
    (owned : v.program.storage.localView id = false) :
    ∃ pos t old, v.program.storage.root id = some pos ∧
      Run v.program (trace ++ v.program.storage.release pos) pc (i+1) t ∧
      Released v.program.storage pos s t old := by
  obtain ⟨_, _, _, atPC, action, read⟩ := v.instruction found hit
  obtain ⟨_, _, raw, code, _, before⟩ := v.simulates run
  cases atPC.symm.trans code
  obtain ⟨_, _, current, _, expanded⟩ := v.block found
  cases current.symm.trans atPC
  obtain ⟨t, done, _⟩ := v.step before expanded action
  have lifted := read
  simp only [Storage.instruction, op] at lifted
  split at lifted <;> try contradiction
  obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp lifted
  simp only [owned, Bool.false_eq_true, ↓reduceIte] at more
  obtain ⟨pos, address, final⟩ := Option.bind_eq_some_iff.mp more
  cases final
  obtain ⟨old, released⟩ := release (v.visible address) done
  exact ⟨_, _, _, address, .instruction run found hit read done, released⟩

/-- Every omitted bounds test in the linked function has the full-string
operand proof. This includes syntactically unreachable blocks. -/
theorem Linked.endpoints (found : v.program.storage.fn.code.blocks[pc]? = some b)
    (hit : b.insts[i]? = some ins) {dst src lo hi : Wire.Id .reg}
    (slice : ins.op = .strSlice dst src lo hi .proved)
    {regs out : Bounds.Registers} {memory : Wire.Place → Option (List UInt8)}
    (ran : ((history b i).take 4).reverse.foldlM (Bounds.eval memory) regs = some out) :
    ∃ data, out src = some (.text data) ∧ out lo = some (.word 0) ∧
      out hi = some (.word data.length) ∧ data.length < 2^64 := by
  obtain ⟨_, _, _, _, _, read⟩ := v.instruction found hit
  exact Bounds.endpoints (Storage.bounds read slice) ran

end Blood.Compiler.BIR.Ownership
