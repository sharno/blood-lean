import Blood.Compiler.BIR.Ownership.Address

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)
open Compiler.Ownership (Borrowed Written loans take_lookup put_lookup)

variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}
variable {f : Storage} {r : Wire.Id .reg} {id : Wire.Id .slot} {pos : Place}
  {wire : Wire.Place} {src : Nat}

theorem visible_reg (bound : i < f.fn.code.regs.length) : Visible f (temp i) := by
  simp [Visible, temp]
  omega

theorem Linked.visible (cert : Linked bytes graph duty)
    (root : cert.program.storage.root id = some pos) :
    Visible cert.program.storage pos := by
  have size := (Storage.original cert.layout).2.1
  simp only [Storage.root] at root
  split at root <;> try contradiction
  split at root
  · cases root; simp [Visible, temp, slot]
  · cases root; apply visible_reg; omega

/-- Replacement can never name the source register as its destination,
even when the target is a spilled register. -/
theorem Linked.separate (cert : Linked bytes graph duty)
    (root : cert.program.storage.root id = some pos)
    (direct : cert.program.storage.reg r = some src) :
    Visible cert.program.storage (temp src) ∧ temp src ≠ pos := by
  have size := (Storage.original cert.layout).2.1
  constructor
  · simp [Storage.reg] at direct
    apply visible_reg
    omega
  · intro eq
    subst pos
    exact Nat.lt_irrefl _ (Storage.apart direct root)

/-- A field uses a local base, while any spill uses a reserved
register. In either case destruction stays away from its source. -/
theorem Linked.destination (cert : Linked bytes graph duty)
    (place : cert.program.storage.destination wire = some pos)
    (direct : cert.program.storage.reg r = some src) :
    Visible cert.program.storage pos ∧
    Visible cert.program.storage (temp src) ∧ temp src ≠ pos := by
  rcases destination_cases place with ⟨_, root⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · exact ⟨cert.visible root, cert.separate root direct⟩
  · have size := (Storage.original cert.layout).2.1
    simp [Storage.reg] at direct
    refine ⟨by simp [Visible, temp], visible_reg ?_, by simp [temp]⟩
    omega

/-- Read the operands from the original physical instruction. -/
theorem replace_operands (store : ins.op = .store wire r)
    (effect : ins.ownership = some (.replace (.root wire) (.consume r)))
    (read : f.instruction (history b i) ins = some a) :
    ∃ target, f.destination wire = some target ∧
      f.reg r = some r.index ∧ f.mode r = some .owned ∧ a = .replace target r.index := by
  simp only [Storage.instruction, store, effect, Storage.write] at read
  obtain ⟨target, place, tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨src, direct, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, owns, endAt⟩ := Option.bind_eq_some_iff.mp tail
  have h := direct
  simp [Storage.reg] at h
  obtain ⟨_, rfl⟩ := h
  cases endAt
  simp [guard] at owns
  exact ⟨_, place, direct, owns, rfl⟩

/-- Both sides of an overwriting transfer, including the old lender's
revocation and the exact identity of its replacement. -/
structure Replaced (f : Storage) (p : Place) (src : Nat) (s t : State)
    (old fresh : Place) : Prop where
  /-- The previous owner was consumed and the target became vacant. -/
  release : ∃ mid, Released f p s mid old
  /-- The new owner was in the source register at the beginning. -/
  incoming : s.store.lookup (temp src) = some (.owner fresh)
  /-- The source no longer owns a value. -/
  moved : t.store.lookup (temp src) = some .hole
  /-- The destination holds exactly that new identity. -/
  placed : t.store.lookup p = some (.owner fresh)
  /-- The release is the only consumption in the physical instruction. -/
  recorded : t.history = ⟨old, s.mode⟩ :: s.history
  /-- The two identities are distinct even if their string bytes agree. -/
  distinct : old ≠ fresh
  /-- Restoring the slot cannot restore a loan of the old identity. -/
  invalidated : ¬ Borrowed t.store p
  /-- The stale handle itself cannot be read. -/
  revoked : ∀ {q value}, Visible f q → q ≠ p → s.store.lookup q = some value →
    .storage p ∈ loans value → Store.fetch q t.store = none

private theorem filling (did : perform s (.fill pos src) = some t) :
    ∃ val rest, Store.take (temp src) s.store = some (val, rest) ∧
      Store.put pos val rest = some t.store ∧ t.history = s.history := by
  obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp did
  unfold Compiler.execute at ran
  split at ran <;> try contradiction
  change Store.move (temp src) pos s.store = some _ at ran
  obtain ⟨⟨_, _⟩, take, put⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨_, _, take, put, rfl⟩

theorem active {token : Place} (hit : t.store.lookup pos = some (.owner token)) :
    token ∈ inventory t.store := by
  obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (pos, Cell.owner token) ∈ t.store := by rw [eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
  exact List.mem_flatMap.mpr ⟨_, mem, List.mem_singleton_self _⟩

private theorem replaced {x : Subject} {old : Place}
    (visible : Visible f (temp src)) (diff : temp src ≠ pos)
    (mode : f.fn.frames.regs[src]? = some .owned)
    (released : Released f pos s u old)
    (checked : fits f x u = true) (wrote : perform u (.fill pos src) = some t)
    (safe : Sound x duty trace pc i t) : ∃ fresh, Replaced f pos src s t old fresh := by
  obtain ⟨value, _, taken, put, history⟩ := filling wrote
  obtain ⟨lookup, present, vacated⟩ := take_lookup taken
  have hit := Option.filter_eq_some_iff.mpr ⟨lookup, present⟩
  have role : f.role x.body (temp src) = some .owner := by simp [Storage.role, temp, mode]
  obtain ⟨fresh, rfl⟩ := Representation.owner checked role hit
  have write := put_lookup put
  have placed : t.store.lookup pos = some (.owner fresh) := by rw [write, ite_eq_left rfl]; rfl
  have hole : t.store.lookup (temp src) = some .hole :=
    write.stable diff (fun _ => rfl) (by rw [vacated, ite_eq_left rfl]; rfl)
  have recorded := history.trans released.recorded
  refine ⟨fresh, ⟨u, released⟩, released.prior visible diff lookup, hole,
    placed, recorded, ?_, write.invalidates, ?_⟩
  · intro same
    subst fresh
    exact safe.spent (by simp [recorded]) (active placed)
  · intro q cell seen other before loan
    have revoked := released.revoked seen other before loan
    have empty : t.store.lookup q = some .hole := by
      by_cases arg : q = temp src
      · exact arg.symm ▸ hole
      · exact write.stable other (fun _ => rfl) (vacated.stable arg (fun _ => rfl) revoked)
    rw [Store.fetch, empty]
    rfl

/-- Every reachable physical replacing store consumes exactly the old
identity, installs the actual source owner, and kills stale aliases.
The inputs are an instruction position and its raw operands. -/
theorem Linked.replacement (cert : Linked bytes graph duty)
    (run : Run cert.program trace pc i s)
    (found : cert.program.storage.fn.code.blocks[pc]? = some b) (hit : b.insts[i]? = some ins)
    (store : ins.op = .store wire r)
    (effect : ins.ownership = some (.replace (.root wire) (.consume r))) :
    ∃ target t old fresh,
      cert.program.storage.destination wire = some target ∧
      Run cert.program (trace ++ (Action.replace target r.index).steps cert.program.storage)
        pc (i+1) t ∧ Replaced cert.program.storage target r.index s t old fresh := by
  obtain ⟨_, c, a, atPC, action, read⟩ := cert.instruction found hit
  obtain ⟨target, place, reg, owns, rfl⟩ := replace_operands store effect read
  obtain ⟨targetOK, visible, diff⟩ := cert.destination place reg
  obtain ⟨_, _, raw, code, _, before⟩ := cert.simulates run
  cases atPC.symm.trans code
  obtain ⟨_, _, current, _, expanded⟩ := cert.block found
  cases current.symm.trans atPC
  obtain ⟨t, done, reached⟩ := cert.step before expanded action
  obtain ⟨mid, _, drop, during, _⟩ := cert.cut run found hit read
    (xs := cert.program.storage.release target) (ys := [.fill target r.index]) rfl
  obtain ⟨old, released⟩ := release targetOK drop
  have wrote : perform mid (.fill target r.index) = some t := by
    simp only [Action.perform, Action.steps, List.foldlM_append, drop, Option.bind_eq_bind,
      Option.bind_some, List.foldlM_cons, List.foldlM_nil, Option.pure_def] at done
    obtain ⟨_, did, eq⟩ := Option.bind_eq_some_iff.mp done
    cases eq
    exact did
  have check := Representation.preserved cert.verified cert.roles during
  obtain ⟨fresh, proof⟩ := replaced visible diff owns released check wrote (cert.verified.sound reached)
  exact ⟨target, t, old, fresh, place, .instruction run found hit read done, proof⟩

end Blood.Compiler.BIR.Ownership
