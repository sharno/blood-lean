import Blood.Compiler.BIR.Ownership.Owners

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)
variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}
variable {frame : Storage} {dst : Wire.Id .reg} {ref : Wire.Id .reference}
  {args : List (Wire.Id .reg)} {op : Op}

private theorem direct_regs {regs : List Nat} (ok : args.mapM frame.reg = some regs) :
    regs = args.map Wire.Id.index := by
  induction args generalizing regs with
  | nil => cases ok; rfl
  | cons r rs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_, first, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, rest, done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    unfold Storage.reg at first
    split at first <;> try contradiction
    cases first
    rw [ih rest, List.map_cons]

/-- An actual constructor has precisely one operand for each declared
field. Its type ordinal may differ from the field's ordinal only when
both are views of the same physical element type. -/
structure Construction (frame : Storage) (dst : Wire.Id .reg) (ref : Wire.Id .reference)
    (args : List (Wire.Id .reg)) (op : Op) (parent : Wire.Id .type) (d : Wire.RecordDef)
    (ids : List (Wire.Id .type)) : Prop where
  /-- Destination's real register and nominal declaration. -/
  register : frame.fn.code.regs[dst.index]? = some parent
  /-- Only ordinary records of shared handles. -/
  layout : viewRecord frame.physical parent.index = some d
  /-- The operation uses exactly the reference of its result. -/
  reference : d.ref = ref
  /-- No missing, reordered or extra operands in the lifted operation. -/
  operation : op = .make dst.index (.record parent.index (ids.map Wire.Id.index))
    (args.map Wire.Id.index)
  /-- Exact physical arity. -/
  arity : d.fields.length = args.length
  /-- Both original ordinal lookups are preserved. -/
  operand : ∀ {i : Nat} {f : Wire.Field}, d.fields[i]? = some f →
    ∃ (r : Wire.Id .reg) (ty elem : Wire.Id .type), args[i]? = some r ∧ ids[i]? = some ty ∧
      frame.fn.code.regs[r.index]? = some ty ∧
      frame.physical.types[f.ty.index]? = some (.view elem) ∧
      frame.physical.types[ty.index]? = some (.view elem)

theorem constructed (ok : frame.pack dst ref args = some op) :
    ∃ parent d ids, Construction frame dst ref args op parent d ids := by
  simp only [Storage.pack, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨out, available, parent, dest, d, layout, _, same, regs, direct, ids, types,
    _, valid, rfl⟩ := ok
  simp [guard] at same valid
  obtain ⟨size, indexed⟩ := mapped types
  have len := Wire.Layout.aligned_length valid
  refine ⟨parent, d, ids, dest, layout, same.1, ?_, len.trans size.symm, ?_⟩
  · rw [direct_regs direct]
    unfold Storage.reg at available
    split at available <;> try contradiction
    cases available
    rfl
  · intro i field atField
    obtain ⟨ty, lookup, matchTy⟩ := Wire.Layout.aligned_get valid atField
    obtain ⟨elem, fTy, argTy⟩ := viewField_same matchTy
    obtain ⟨arg, hit, rTy⟩ := Option.bind_eq_some_iff.mp ((indexed i).trans lookup)
    exact ⟨arg, ty, elem, hit, lookup, rTy, fTy, argTy⟩

theorem Representation.views {f : Storage} {x : Subject} {pos : Place} {val : Cell Place}
    {parent arity : Nat} (ok : fits f x s = true)
    (role : f.role x.body pos = some (.views parent arity))
    (hit : Store.fetch pos s.store = some val) :
    ∃ ids sources, val = .package (.record parent ids) sources ∧
      ids.length = arity ∧ sources.length = arity := by
  obtain ⟨whereAt, present⟩ := Option.filter_eq_some_iff.mp hit
  have rep := Representation.atPlace ok whereAt
  rw [role] at rep
  cases val with
  | «package» shape parts =>
    cases shape with
    | array => contradiction
    | record id fields =>
      simp [agrees] at rep
      obtain ⟨⟨rfl, rfl⟩, eq⟩ := rep
      exact ⟨fields, parts, rfl, eq, rfl⟩
  | bits | owner | hole | loan => contradiction

/-- A completed return always has an available payload. -/
private theorem result_present {x : Subject} {reg : Nat}
    (ok : Discharged x duty (.ret reg) reg .success s) :
    ∃ val, Store.fetch (temp reg) s.store = some val := by
  have accepted := ok.accepted
  simp only [Compiler.Ownership.output, Body.outputWith, fetch_erase] at accepted
  cases got : Store.fetch (temp reg) s.store with
  | some val => exact ⟨val, rfl⟩
  | none =>
    simp only [got, Option.map_none] at accepted
    split at accepted <;> contradiction

variable (v : Linked bytes graph duty)

/-- Successful lifting witnesses the declaration and every physical type
edge of a constructor, even for instructions outside the chosen trace. -/
theorem Linked.construction (found : v.program.storage.fn.code.blocks[pc]? = some b)
    (hit : b.insts[i]? = some ins) (made : ins.op = .make dst ref args) :
    ∃ c op parent d ids, v.program.code[pc]? = some c ∧ c.actions[i]? = some (.run op) ∧
      Construction v.program.storage dst ref args op parent d ids ∧
      declaration v.wire.program parent.index = some d := by
  obtain ⟨_, c, a, atCode, atInst, action⟩ := v.instruction found hit
  simp only [Storage.instruction, made] at action
  obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp action
  obtain ⟨op, make, done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  obtain ⟨parent, d, ids, valid⟩ := constructed make
  have decl := (viewRecord_declared valid.layout).1
  rw [(Storage.original v.layout).2.2.1] at decl
  exact ⟨c, op, parent, d, ids, atCode, atInst, valid, decl⟩

open Compiler.Ownership (Backed Declared Grants)

/-- Returning a record of views supplies a live and authorized lender
for every physical field, at precisely that field's output path. -/
theorem Linked.bundle (run : Run v.program trace pc b.insts.length s)
    (found : v.program.storage.fn.code.blocks[pc]? = some b)
    {r : Wire.Id .reg} {origin : Option (Wire.Id .origin)} (ret : b.term = .ret r origin)
    {d : Wire.RecordDef}
    (layout : viewRecord v.wire.program v.program.storage.fn.code.result.index = some d) :
    ∃ ids sources, Store.fetch (temp r.index) s.store =
        some (.package (.record v.program.storage.fn.code.result.index ids) sources) ∧
      ids.length = d.fields.length ∧ sources.length = d.fields.length ∧
      ∀ {k : Nat} {field : Wire.Field}, d.fields[k]? = some field →
        ∃ lender, sources[k]? = some lender ∧
          Backed v.program.subject.body s.store lender ∧
          Survives v.program.subject.body s.store lender ∧ Declared graph [.field k] lender := by
  have exit := v.returned run found ret
  obtain ⟨val, live⟩ := result_present exit
  obtain ⟨_, _, _, matched, _⟩ := v.block found
  have physical := (Storage.original v.layout).2.2.1
  have control := matched.control
  simp only [ret, Storage.terminator] at control
  obtain ⟨_, permit, _⟩ := Option.bind_eq_some_iff.mp control
  simp [guard, physical, layout] at permit
  have role : v.program.storage.role v.program.subject.body (temp r.index) =
      some (.views v.program.storage.fn.code.result.index d.fields.length) := by
    have mode := permit.2.2
    simp only [Storage.mode] at mode
    simp [Storage.role, temp, mode, permit.2.1, physical, layout]
  obtain ⟨ids, sources, rfl, count, size⟩ := Representation.views (v.represented run) role live
  refine ⟨ids, sources, live, count, size, ?_⟩
  intro k field hit
  have bound : k < sources.length := size.symm ▸ (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨backed, survives, declared⟩ := exit.component live (List.getElem?_eq_getElem bound)
  refine ⟨_, List.getElem?_eq_getElem bound, backed, survives, ?_⟩
  simpa only [Shape.output, Declared, Grants, v.signature.1, v.effects.2.2] using declared

end Blood.Compiler.BIR.Ownership
