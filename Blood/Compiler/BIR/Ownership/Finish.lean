import Blood.Compiler.BIR.Ownership.Replay

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)

/-- Replay a route all the way to a physical return. The result is
the final machine position paired with its wire return register. -/
def finish (p : Program) (route : List Nat) : Option (Position × Wire.Id .reg) := do
  let entry ← route.foldlM (hop p) ⟨0, [], beginState p.subject⟩
  let b ← p.storage.fn.code.blocks[entry.pc]?
  let .ret r _ := b.term | none
  let out ← execute p entry b.insts.length
  return (out, r)

/-- Reaching the return in the physical body, prior to transferring
the payload to the caller. -/
def Returns (p : Program) (out : Position) (r : Wire.Id .reg) : Prop :=
  ∃ b origin, p.storage.fn.code.blocks[out.pc]? = some b ∧ b.term = .ret r origin ∧
    Run p out.trace out.pc b.insts.length out.state

variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}
variable {out : Position} {route : List Nat} {r : Wire.Id .reg}

/-- The evaluator has exactly the returning paths of the small-step
machine. No certificate is required for the equivalence. -/
theorem finished : (∃ route, finish p route = some (out, r)) ↔ Returns p out r := by
  constructor
  · rintro ⟨path, did⟩
    obtain ⟨entry, pathIn, more⟩ := Option.bind_eq_some_iff.mp did
    obtain ⟨block, found, more⟩ := Option.bind_eq_some_iff.mp more
    split at more
    · next reg origin ret =>
        obtain ⟨pos, ran, same⟩ := Option.bind_eq_some_iff.mp more
        cases same
        obtain ⟨loc, run⟩ := execute_sound (entered pathIn) ran
        exact ⟨block, origin, loc.symm ▸ found, ret, run⟩
    · contradiction
  · rintro ⟨block, origin, found, ret, run⟩
    obtain ⟨path, did⟩ := run.replayed
    obtain ⟨entry, pathIn, ran⟩ := Option.bind_eq_some_iff.mp did
    have same : out.pc = entry.pc := (execute_sound (entered pathIn) ran).1
    have blockAt : p.storage.fn.code.blocks[entry.pc]? = some block := same ▸ found
    exact ⟨path, by simp [finish, pathIn, blockAt, ret, ran]⟩

theorem Linked.replay_return (cert : Linked bytes graph duty)
    (did : finish cert.program route = some (out, r)) :
    Discharged cert.program.subject duty (.ret r.index) r.index .success out.state := by
  obtain ⟨_, _, found, ret, run⟩ := finished.mp ⟨route, did⟩
  exact cert.returned run found ret

end Blood.Compiler.BIR.Ownership
