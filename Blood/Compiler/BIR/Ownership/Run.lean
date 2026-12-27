import Blood.Compiler.BIR.Ownership.Check

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)

/-- Execute a store operation without consulting the type, effect,
origin or cleanup checks. -/
def perform (s : State) (op : Op) := Cleanup.step (standalone op) s

/-- One physical instruction can take several primitive steps. -/
def Action.perform (frame : Storage) (s : State) (a : Action) :=
  (a.steps frame).foldlM Ownership.perform s

/-- Branches need initialized conditions and returns need payloads. -/
def ready (state : State) : Wire.Terminator → Bool
  | .jump _ => true
  | .branch r .. => Store.bits state.store r.index
  | .ret r _ => (Store.fetch (temp r.index) state.store).isSome
  | .switch .. | .trap .. | .interrupt .. => false

/-- Operational prefixes using physical instruction positions, the
original wire successor list and the unguarded store operations.
Both outcomes of every branch are possible. -/
inductive Run (p : Program) : List Op → Nat → Nat → State → Prop where
  /-- Library entry is the first block. -/
  | entry : Run p [] 0 0 (beginState p.subject)
  /-- An actual instruction and every effect of its execution. -/
  | instruction {trace : List Op} {pc i : Nat} {s t : State}
      {b : Wire.Block} {ins : Wire.Instruction} {a : Action}
      (before : Run p trace pc i s)
      (found : p.storage.fn.code.blocks[pc]? = some b) (hit : b.insts[i]? = some ins)
      (read : p.storage.instruction (history b i) ins = some a)
      (did : a.perform p.storage s = some t) :
      Run p (trace ++ a.steps p.storage) pc (i+1) t
  /-- A terminator with a valid operand and an actual successor. -/
  | transfer {trace : List Op} {pc : Nat} {s : State} {b : Wire.Block} {dst : Wire.Id .block}
      (before : Run p trace pc b.insts.length s)
      (found : p.storage.fn.code.blocks[pc]? = some b)
      (enabled : ready s b.term = true) (edge : dst ∈ b.term.targets) :
      Run p trace dst.index 0 s

variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}
variable {body : Body} {op : Op} {prior ops later : List Op} {blk : Block}
  {frame : Storage} {term : Term} {raw : Wire.Terminator}

/-- Checks do not change a primitive's effect. -/
theorem unguarded (did : advance (.plain body) s op = some t) : perform s op = some t := by
  obtain ⟨action, decoded, ran⟩ := Option.bind_eq_some_iff.mp did
  simp only [Compiler.Ownership.decode] at decoded
  have eq := Option.some.inj (Option.filter_eq_some_iff.mp decoded).1
  subst action
  exact ran

/-- Progress for an arbitrary part of a physical instruction, starting
at any corresponding point of the unified ownership execution. -/
theorem segment (cert : Compiler.Ownership.Verified (.plain body) duty)
    (before : Reached (.plain body) trace pc prior.length s)
    (found : body.blocks[pc]? = some blk) (part : blk.ops = prior ++ ops ++ later) :
    ∃ t, ops.foldlM perform s = some t ∧
      Reached (.plain body) (trace ++ ops) pc (prior ++ ops).length t := by
  induction ops generalizing prior trace s with
  | nil => exact ⟨s, rfl, by simpa⟩
  | cons op ops ih =>
    have hit : blk.ops[prior.length]? = some op := by
      rw [part, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    obtain ⟨base, xs, ys, entered, decomp, _, prefixRan⟩ := (before.located cert).before found hit
    obtain ⟨_, _, mid, _, _, did, _⟩ := cert.instruction entered found decomp prefixRan
    have one : Reached (.plain body) (trace ++ [op]) pc (prior ++ [op]).length mid := by
      simpa using Reached.instruction before found hit did
    obtain ⟨out, ran, next⟩ := ih one (by simp [part])
    refine ⟨out, ?_, by simpa using next⟩
    rw [List.foldlM_cons]
    exact Option.bind_eq_some_iff.mpr ⟨_, unguarded did, ran⟩

/-- Exact availability and control choices at the wire boundary. -/
theorem transfer (ok : frame.terminator raw = some term) :
    ready s raw = available term s.store ∧
      (∀ dst ∈ raw.targets, Next term dst.index) ∧
      (∀ j, Next term j → ∃ dst ∈ raw.targets, dst.index = j) := by
  cases raw with
  | jump n =>
    cases ok
    refine ⟨rfl, ?_, ?_⟩
    · intro dst mem
      simp only [Wire.Terminator.targets, List.mem_singleton] at mem
      exact mem.symm ▸ Next.jump _
    · rintro j ⟨⟩
      exact ⟨n, by simp [Wire.Terminator.targets], rfl⟩
  | branch r yes no w =>
    obtain ⟨_, direct, result⟩ := Option.bind_eq_some_iff.mp ok
    simp [Storage.reg] at direct
    obtain ⟨_, rfl⟩ := direct
    cases result
    refine ⟨rfl, ?_, ?_⟩
    · intro dst mem
      simp only [Wire.Terminator.targets, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .yes
      · exact .no
    · intro j next
      cases next with
      | yes => exact ⟨yes, by simp [Wire.Terminator.targets], rfl⟩
      | no => exact ⟨no, by simp [Wire.Terminator.targets], rfl⟩
  | ret r src =>
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, direct, result⟩ := Option.bind_eq_some_iff.mp more
    simp [Storage.reg] at direct
    obtain ⟨_, rfl⟩ := direct
    cases result
    exact ⟨rfl, by simp [Wire.Terminator.targets], fun _ next => by cases next⟩
  | trap | interrupt | switch => contradiction

end Blood.Compiler.BIR.Ownership
