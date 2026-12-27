import Blood.Compiler.BIR.Ownership.Contract

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)
variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}
variable {pos token : Place} {r : Wire.Id .reg} {idx : Wire.Id .type}
  {ref : Wire.Id .reference} {value : Cell Place}

/-- The conserved identity of an occupied slot has its original
type ordinal, still occurs exactly once and has never been released. -/
structure CurrentOwner (b : Body) (s : State) (pos token : Place) : Prop where
  /-- Origin in the initial resource inventory. -/
  input : token ∈ b.owners
  /-- Type identity is preserved across moves. -/
  sameType : ∃ ty, b.typeId pos = some ty ∧ b.typeId token = some ty
  /-- The slot currently supplies this identity. -/
  occupant : s.store.lookup pos = some (.owner token)
  /-- No other occurrence in any other slot. -/
  unique : (inventory s.store).count token = 1
  /-- The identity is absent from the consumed set. -/
  fresh : token ∉ s.history.map Cleanup.Event.input

variable (v : Linked bytes graph duty)

/-- This includes physical registers, locals, subfields and spills. -/
theorem Linked.owner_at (run : Run v.program trace pc i s)
    (hit : s.store.lookup pos = some (.owner token)) :
    CurrentOwner v.program.subject.body s pos token := by
  obtain ⟨_, _, _, _, _, safe, _⟩ := v.sound run
  have live := active hit
  have fresh : token ∉ s.history.map Cleanup.Event.input :=
    fun consumed => safe.spent consumed live
  have once := safe.once token
  simp only [Cleanup.State.ledger, List.count_append, List.count_eq_zero_of_not_mem fresh,
    Nat.zero_add] at once
  split at once
  · next member =>
      exact ⟨member, Representation.identity_type (v.represented run) hit, hit, once, fresh⟩
  · exact False.elim (List.count_eq_zero.mp once live)

/-- The type ID in a register declaration refers to the module table,
even when the module has additional private destruction registers. -/
theorem Linked.register_type (get : v.program.storage.fn.code.regs[r.index]? = some idx) :
    v.program.subject.body.typeId (temp r.index) = some idx.index := by
  have bound := (List.getElem?_eq_some_iff.mp get).choose
  simp only [Program.subject, Subject.body, Storage.body, Body.typeId, Body.rootType, temp]
  rw [List.getElem?_append_left (by simpa), List.getElem?_map, get]
  rfl

/-- A record type retains its declaration identity through lifting.
Two unrelated nominal types can have byte-identical field lists. -/
theorem Linked.record_type (node : v.wire.program.types[j]? = some (.record ref)) :
    ∃ k, v.wire.program.order[k]? = some ref ∧
      v.program.subject.body.types[j]? = some (.named [k] false []) := by
  obtain ⟨_, _, _, ts, decoded, types⟩ := Storage.original v.layout
  obtain ⟨len, each⟩ := mapped decoded
  have bound : j < ts.length := len ▸ (List.getElem?_eq_some_iff.mp node).choose
  have atType := each j
  rw [node, List.getElem?_eq_getElem bound] at atType
  change nominal v.wire.program ref = some _ at atType
  obtain ⟨k, loc, eq⟩ := Option.bind_eq_some_iff.mp atType
  obtain ⟨room, actual, _⟩ := List.idxOf?_eq_some_iff.mp loc
  refine ⟨k, List.getElem?_eq_some_iff.mpr ⟨room, actual⟩, ?_⟩
  change v.program.storage.types[j]? = _
  rw [types, List.getElem?_append_left bound, List.getElem?_eq_getElem bound]
  exact eq.symm

/-- A plain reference-counting mode does not grant bitwise copies
of linear records. Every live result is a unique, unconsumed owner
whose input had exactly the same type ID. -/
theorem Linked.plain_record (run : Run v.program trace pc i s)
    (get : v.program.storage.fn.code.regs[r.index]? = some idx)
    (node : v.wire.program.types[idx.index]? = some (.record ref))
    (linear : ticket v.wire.program idx = true)
    (mode : v.program.storage.mode r = some .plain)
    (hit : Store.fetch (temp r.index) s.store = some value) :
    ∃ token, value = .owner token ∧ CurrentOwner v.program.subject.body s (temp r.index) token ∧
      v.program.subject.body.typeId token = some idx.index := by
  obtain ⟨k, _, ty⟩ := v.record_type node
  have ordinal := v.register_type get
  have role : v.program.storage.role v.program.subject.body (temp r.index) = some .owner := by
    simp only [Storage.mode] at mode
    have physical := (Storage.original v.layout).2.2.1
    simp only [Storage.role, temp, mode, get, Option.bind_eq_bind, Option.bind_some,
      physical, ticket_excludes_views linear]
    unfold natural Body.typeOf
    simp only [temp] at ordinal
    rw [ordinal]
    simp [ty]
  obtain ⟨token, rfl⟩ := Representation.owner (v.represented run) role hit
  have owner := v.owner_at run (Option.filter_eq_some_iff.mp hit).1
  obtain ⟨_, idAt, input⟩ := owner.sameType
  exact ⟨_, rfl, owner, input.trans (idAt.symm.trans ordinal)⟩

end Blood.Compiler.BIR.Ownership
