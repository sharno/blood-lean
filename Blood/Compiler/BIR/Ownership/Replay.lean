import Blood.Compiler.BIR.Ownership.Contract

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)

/-- A physical control location, the actions already taken, and their
effect on ownership. The instruction ordinal is supplied to the evaluator. -/
structure Position where
  /-- Zero-based physical block label. -/
  pc : Nat
  /-- Includes expanded destruction steps. -/
  trace : List Op
  /-- Current store, cancellation masks and consumption history. -/
  state : State

/-- Interpret the first `i` physical instructions of one block.
The selector uses the original instruction order and operands.
It never consults a flow certificate or the expected graph. -/
def execute (p : Program) (entry : Position) : Nat → Option Position
  | 0 => some entry
  | i+1 => do
    let here ← execute p entry i
    let b ← p.storage.fn.code.blocks[here.pc]?
    let ins ← b.insts[i]?
    let a ← p.storage.instruction (history b i) ins
    let t ← a.perform p.storage here.state
    return ⟨here.pc, here.trace ++ a.steps p.storage, t⟩

/-- Take a requested edge only after executing its entire predecessor.
A route names targets in execution order, omitting the initial block. -/
def hop (p : Program) (entry : Position) (dst : Nat) : Option Position := do
  let b ← p.storage.fn.code.blocks[entry.pc]?
  let here ← execute p entry b.insts.length
  guard (ready here.state b.term && b.term.targets.any (·.index == dst))
  return ⟨dst, here.trace, here.state⟩

/-- Replay a route and an instruction prefix at its destination. -/
def replay (p : Program) (route : List Nat) (i : Nat) : Option Position := do
  let entry ← route.foldlM (hop p) ⟨0, [], beginState p.subject⟩
  execute p entry i

variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}
variable {entry here : Position} {route : List Nat}

theorem execute_sound (start : Run p entry.trace entry.pc 0 entry.state)
    (did : execute p entry i = some here) :
    here.pc = entry.pc ∧ Run p here.trace here.pc i here.state := by
  induction i generalizing here with
  | zero =>
    cases did
    exact ⟨rfl, start⟩
  | succ i ih =>
    rw [execute] at did
    obtain ⟨pos, ran, rest⟩ := Option.bind_eq_some_iff.mp did
    obtain ⟨block, found, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨op, hit, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨action, read, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨after, performed, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨same, before⟩ := ih ran
    exact ⟨same, .instruction before found hit read performed⟩

theorem hop_sound (start : Run p entry.trace entry.pc 0 entry.state)
    (did : hop p entry j = some here) : Run p here.trace here.pc 0 here.state := by
  obtain ⟨block, found, rest⟩ := Option.bind_eq_some_iff.mp did
  obtain ⟨pos, ran, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨same, before⟩ := execute_sound start ran
  have physical : p.storage.fn.code.blocks[pos.pc]? = some block := by rw [same, found]
  simp only [guard, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at rest
  split at rest
  · next ok =>
      obtain ⟨enabled, dst, edge, rfl⟩ := ok
      cases rest
      exact .transfer before physical enabled edge
  · contradiction

/-- After replaying every edge, evaluation has reached the target
block exactly at the beginning. -/
theorem entered (path : route.foldlM (hop p) ⟨0, [], beginState p.subject⟩ = some entry) :
    Run p entry.trace entry.pc 0 entry.state := by
  suffices reaches : ∀ e : Position, Run p e.trace e.pc 0 e.state →
      ∀ out : Position, route.foldlM (hop p) e = some out → Run p out.trace out.pc 0 out.state from
    reaches _ .entry entry path
  clear path
  induction route with
  | nil => rintro e start out h; cases h; exact start
  | cons dst route ih =>
    intro e start out h
    rw [List.foldlM_cons] at h
    obtain ⟨mid, moved, rest⟩ := Option.bind_eq_some_iff.mp h
    exact ih mid (hop_sound start moved) out rest

/-- Every successful replay witnesses an operational prefix with
exactly that location, history and store. -/
theorem replay_sound (did : replay p route i = some here) :
    Run p here.trace here.pc i here.state := by
  obtain ⟨pos, path, ran⟩ := Option.bind_eq_some_iff.mp did
  exact (execute_sound (entered path) ran).2

/-- A finite operational prefix always has a replay route. This is
independent of typing and of how the prefix was chosen. -/
theorem Run.replayed (run : Run p trace pc i s) :
    ∃ route, replay p route i = some ⟨pc, trace, s⟩ := by
  induction run with
  | entry => exact ⟨[], rfl⟩
  | @instruction prev pc i before after b ins a _ found hit read performed ih =>
    obtain ⟨route, path⟩ := ih
    obtain ⟨pos, entered, atStep⟩ := Option.bind_eq_some_iff.mp path
    exact ⟨route, Option.bind_eq_some_iff.mpr
      ⟨pos, entered, by simp [execute, atStep, found, hit, read, performed]⟩⟩
  | @transfer prev pc s b dst before found enabled edge ih =>
    obtain ⟨route, path⟩ := ih
    obtain ⟨pos, pathIn, atEnd⟩ := Option.bind_eq_some_iff.mp path
    have same : pc = pos.pc := (execute_sound (entered pathIn) atEnd).1
    have accepted : b.term.targets.any (·.index == dst.index) = true :=
      List.any_eq_true.mpr ⟨dst, edge, by simp⟩
    have take : hop p pos dst.index = some ⟨dst.index, prev, s⟩ := by
      unfold hop
      refine Option.bind_eq_some_iff.mpr ⟨b, same ▸ found, ?_⟩
      refine Option.bind_eq_some_iff.mpr ⟨_, atEnd, ?_⟩
      simp only [enabled, accepted]
      rfl
    exact ⟨route ++ [dst.index], by simp [replay, pathIn, take, execute]⟩

end Blood.Compiler.BIR.Ownership
