import Blood.Compiler.BIR.Ownership.Packages

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)
variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}

/-- A shared handle that goes out of scope cannot have an owned token
to destroy. The lender remains available to any surviving handle. -/
structure Expired (idx : Nat) (s t : State) (lender : Lender) : Prop where
  /-- The local was actually occupied just before the drop. -/
  present : s.store.lookup (slot idx) = some (.loan lender)
  /-- This particular handle has ceased to exist. -/
  empty : t.store.lookup (slot idx) = some .hole
  /-- No destructor has executed. -/
  history : t.history = s.history
  /-- Scope exit preserves the unwind mask. -/
  masks : t.masks = s.masks
  /-- Every surviving handle to the same lender remains usable. -/
  copies : ∀ p, ending [idx] p = false → s.store.lookup p = some (.loan lender) →
    t.store.lookup p = some (.loan lender)

private theorem expires {f : Storage} {id : Nat} {lender : Lender}
    (active : s.store.lookup (slot id) = some (.loan lender))
    (outside : lender.affected (ending [id]) = false)
    (ran : Action.perform f s (.expire id) = some t) : Expired id s t lender := by
  have ok : Cleanup.step (.ordinary (.scopeEnd [id])) s = some t := by
    simp only [Action.perform, Action.steps, List.foldlM_cons, List.foldlM_nil, Option.pure_def] at ran
    obtain ⟨_, hit, done⟩ := Option.bind_eq_some_iff.mp ran
    cases done
    exact hit
  obtain ⟨st, did, rfl⟩ := Option.map_eq_some_iff.mp ok
  change Store.scopeEnd [id] s.store = some st at did
  refine ⟨active, ?_, rfl, rfl, ?_⟩
  · rw [Compiler.Ownership.scope_lookup did, active]
    simp [ending, slot]
  · intro q notEnding copy
    simp only [Compiler.Ownership.scope_lookup did, copy, Option.map_some, notEnding,
      Bool.false_eq_true, ↓reduceIte]
    cases lender with
    | held => rfl
    | storage =>
      simp only [Lender.affected] at outside
      simp [Cell.revoke, outside]

/-- Each reached physical drop of a private view expires that local and
preserves every other copy of the borrowed handle. -/
theorem Linked.expired (v : Linked bytes graph duty) (run : Run v.program trace pc i s)
    (found : v.program.storage.fn.code.blocks[pc]? = some b) (hit : b.insts[i]? = some ins)
    {id : Wire.Id .slot} (op : ins.op = .drop id)
    (shared : v.program.storage.localView id = true) :
    ∃ t lender, Run v.program (trace ++ [.scopeEnd [id.index]]) pc (i+1) t ∧
      Expired id.index s t lender := by
  obtain ⟨_, c, _, atPC, action, read⟩ := v.instruction found hit
  obtain ⟨_, _, _, code, _, before⟩ := v.simulates run
  cases atPC.symm.trans code
  obtain ⟨_, _, current, _, expanded⟩ := v.block found
  cases current.symm.trans atPC
  have lifted := read
  simp only [Storage.instruction, op] at lifted
  split at lifted <;> try contradiction
  obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp lifted
  simp only [shared, ↓reduceIte, Option.pure_def, Option.some.injEq] at more
  subst_vars
  obtain ⟨t, done, _⟩ := v.step before expanded action
  obtain ⟨later, part⟩ := Code.part (frame := v.program.storage) action
  have location : (c.expand v.program.storage).ops[(c.prior v.program.storage i).length]? =
      some (.scopeEnd [id.index]) := by
    rw [part, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  obtain ⟨lender, present, outside⟩ := Representation.can_end v.verified v.roles before expanded location
  exact ⟨t, lender, .instruction run found hit read done, expires present outside done⟩

end Blood.Compiler.BIR.Ownership
