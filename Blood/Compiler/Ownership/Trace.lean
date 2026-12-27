import Blood.Compiler.Ownership.Effects
import Blood.Compiler.Ownership.Exits

/-! An instruction-level semantics. The counter indexes the original
block and its next instruction. The trace contains the operations
actually executed, including repeated visits to a loop. -/
namespace Blood.Compiler.Ownership
open Cleanup (State Action Schedule step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}
variable {x : Subject} {path : List (Step Unit)} {l : Lender} {result row : Nat}
  {exit : Moves.Exit}
variable {duty : Duties} {prior later : List Op} {mid : State}
variable {trace : List Op} {args : Arguments} {values : Indices} {touch : Touch} {target : Path}

/-- Ghost traces need no bounds. The finite flow certificate does
not carry them, so revisiting a block need not repeat its history of
reads and writes. -/
inductive Reached (x : Subject) : List Op → Nat → Nat → State → Prop where
  /-- Execution starts at the declared entry with a fresh frame. -/
  | start : Reached x [] x.body.entry 0 (beginState x)
  /-- An instruction with a successful raw execution. -/
  | instruction {trace : List Op} {pc i : Nat} {s : State} {blk : Block} {op : Op} {t : State}
      (before : Reached x trace pc i s)
      (found : x.body.blocks[pc]? = some blk) (hit : blk.ops[i]? = some op)
      (ran : advance x s op = some t) : Reached x (trace ++ [op]) pc (i+1) t
  /-- Choose a real successor only at the end of a block. -/
  | branch {trace : List Op} {pc : Nat} {s : State} {blk : Block} {next : Nat}
      (before : Reached x trace pc blk.ops.length s)
      (found : x.body.blocks[pc]? = some blk) (ready : available blk.term s.store = true)
      (edge : Next blk.term next) : Reached x trace next 0 s

/-- Invert an actual program counter into the executed prefix and
the unexecuted suffix of a reachable block. -/
def Located (x : Subject) (pc i : Nat) (mid : State) : Prop :=
  ∃ entry blk prior later, At x pc entry ∧ x.body.blocks[pc]? = some blk ∧
    blk.ops = prior ++ later ∧ prior.length = i ∧ prior.foldlM (advance x) entry = some mid

theorem Located.entry (v : Verified x duty) (ran : At x pc s) : Located x pc 0 s := by
  obtain ⟨block, _, found, _⟩ := v.progress ran
  exact ⟨s, block, [], block.ops, ran, found, rfl, rfl, rfl⟩

theorem Located.before (loc : Located x pc i s)
    (found : x.body.blocks[pc]? = some blk) (hit : blk.ops[i]? = some op) :
    ∃ base prior rest, At x pc base ∧ blk.ops = prior ++ op :: rest ∧ prior.length = i ∧
      prior.foldlM (advance x) base = some s := by
  obtain ⟨base, block, prior, later, entered, atBlock, part, rfl, reached⟩ := loc
  cases atBlock.symm.trans found
  rw [part, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hit
  cases later with
  | nil => contradiction
  | cons first rest =>
    cases hit
    exact ⟨_, _, _, entered, part, rfl, reached⟩

theorem Located.next (loc : Located x pc i s)
    (found : x.body.blocks[pc]? = some blk) (hit : blk.ops[i]? = some op)
    (ran : advance x s op = some t) : Located x pc (i+1) t := by
  obtain ⟨base, prior, rest, entered, part, rfl, reached⟩ := loc.before found hit
  refine ⟨base, blk, prior ++ [op], rest, entered, found, by simp [part], by simp, ?_⟩
  simp only [List.foldlM_append, reached, Option.bind_eq_bind, Option.bind_some,
    List.foldlM_cons, ran, List.foldlM_nil, Option.pure_def]

theorem Located.endBlock (v : Verified x duty) (loc : Located x pc blk.ops.length s)
    (found : x.body.blocks[pc]? = some blk) :
    ∃ entry, At x pc entry ∧ finishBlock x (advance x) blk entry = some s := by
  obtain ⟨base, block, prior, later, entered, atBlock, part, len, reached⟩ := loc
  cases found.symm.trans atBlock
  have empty : later = [] := by
    rw [part, List.length_append] at len
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst later
  rw [List.append_nil] at part
  subst prior
  obtain ⟨_, _, hit, complete⟩ := v.progress entered
  cases found.symm.trans hit
  have executed := (Option.filter_eq_some_iff.mp complete).1
  cases reached.symm.trans executed
  exact ⟨base, entered, complete⟩

theorem Reached.located (ran : Reached x trace pc i s) (v : Verified x duty) : Located x pc i s := by
  induction ran with
  | start => exact .entry v .entry
  | instruction _ found hit did ih => exact ih.next found hit did
  | branch _ found _ edge ih =>
    obtain ⟨_, arrived, done⟩ := ih.endBlock v found
    exact .entry v (.follow arrived found done edge)

theorem Reached.invariant (ran : Reached x trace pc i s) (v : Verified x duty) :
    Invariant x.body s := by
  obtain ⟨_, _, _, _, arrived, found, part, _, reached⟩ := ran.located v
  exact (v.cut arrived found part reached).1

theorem Reached.contains (ran : Reached x trace pc i s) (event : op ∈ trace) :
    op ∈ x.body.blocks.flatMap Block.ops := by
  induction ran with
  | start => contradiction
  | instruction _ found hit _ ih =>
    rcases List.mem_append.mp event with earlier | last
    · exact ih earlier
    · obtain rfl := List.mem_singleton.mp last
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? found, List.mem_of_getElem? hit⟩
  | branch _ _ _ _ ih => exact ih event

end Blood.Compiler.Ownership
