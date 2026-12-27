import Blood.Compiler.Ownership.Safety

namespace Blood.Compiler.Ownership
open Cleanup (State Action Schedule step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}
variable {x : Subject} {path : List (Step Unit)} {l : Lender} {result row : Nat}
  {exit : Moves.Exit}
variable {duty : Duties} {prior later : List Op} {mid : State}
variable {trace : List Op} {args : Arguments} {values : Indices} {touch : Touch} {target : Path}

/-- Executing any block prefix in the block evaluator admits exactly
the sequence of instruction steps at those ordinals. -/
theorem Reached.segment (before : Reached x trace pc prior.length s)
    (found : x.body.blocks[pc]? = some blk) (part : blk.ops = prior ++ ops ++ later)
    (did : ops.foldlM (advance x) s = some t) :
    Reached x (trace ++ ops) pc (prior ++ ops).length t := by
  induction ops generalizing prior s trace with
  | nil => cases did; simpa
  | cons op ops ih =>
    have hit : blk.ops[prior.length]? = some op := by
      rw [part, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    rw [List.foldlM_cons] at did
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp did
    have one : Reached x (trace ++ [op]) pc (prior ++ [op]).length next := by
      simpa using Reached.instruction before found hit first
    simpa using ih one (by simp [part]) rest

theorem Reached.block (before : Reached x trace pc 0 s)
    (found : x.body.blocks[pc]? = some blk) (done : finishBlock x (advance x) blk s = some t) :
    Reached x (trace ++ blk.ops) pc blk.ops.length t :=
  before.segment (prior := []) (later := []) found (by simp) (Option.filter_eq_some_iff.mp done).1

/-- Block-level entry points introduce no spurious states either. -/
theorem traced (atBlock : At x pc s) : ∃ trace, Reached x trace pc 0 s := by
  induction atBlock with
  | entry => exact ⟨[], .start⟩
  | follow _ found done edge ih =>
    obtain ⟨_, before⟩ := ih
    have ready := (Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp done).2).2
    exact ⟨_, .branch (before.block found done) found ready edge⟩

/-- Check one chosen ordinal against the compiled successor list. -/
def acceptsNext (j : Nat) : Term → Bool
  | .jump target => j == target
  | .branch _ left right => j == left || j == right
  | .ret _ | .raise .. | .trap | .unreachable => false

theorem acceptsNext_iff {term : Term} : acceptsNext j term = true ↔ Next term j := by
  constructor
  · cases term <;> simp [acceptsNext]
    · rintro rfl; exact .jump _
    · rintro (rfl | rfl)
      · exact .yes
      · exact .no
  · intro next
    cases next <;> simp [acceptsNext]

/-- An executable witness for a particular finite path. The final
block also executes, so its exit operand must be available. -/
def replay (x : Subject) (pc : Nat) (s : State) (route : List Nat) : Option (Term × State) := do
  let block ← x.body.blocks[pc]?
  let out ← finishBlock x (advance x) block s
  match route with
  | [] => return (block.term, out)
  | j :: rest =>
    if acceptsNext j block.term then replay x j out rest else none

/-- Concrete path tests use exactly the machine covered by soundness. -/
theorem replay_reached {route : List Nat} {term : Term} (atStart : Reached x trace pc 0 s)
    (run : replay x pc s route = some (term, t)) :
    ∃ full j block, x.body.blocks[j]? = some block ∧ block.term = term ∧
      Reached x full j block.ops.length t := by
  induction route generalizing s pc trace with
  | nil =>
    rw [replay] at run
    obtain ⟨block, found, tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨out, done, answer⟩ := Option.bind_eq_some_iff.mp tail
    cases answer
    exact ⟨_, _, _, found, rfl, atStart.block found done⟩
  | cons j rest ih =>
    rw [replay] at run
    obtain ⟨block, found, tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨out, done, answer⟩ := Option.bind_eq_some_iff.mp tail
    simp only at answer
    split at answer <;> try contradiction
    rename_i valid
    have ready := (Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp done).2).2
    exact ih (.branch (atStart.block found done) found ready (acceptsNext_iff.mp valid)) answer

/-- A replay that ends with a structured exit enjoys the same postcondition
as an arbitrary execution. No proof about how the route was chosen is needed. -/
theorem Verified.replayed {route : List Nat} {term : Term}
    (v : Verified x duty) (run : Ownership.replay x x.body.entry (beginState x) route = some (term, t))
    (sent : Cleanup.Sends term result exit) :
    Discharged x duty term result exit t := by
  obtain ⟨_, _, block, found, rfl, ran⟩ := replay_reached .start run
  obtain ⟨_, atBlock, done⟩ := (ran.located v).endBlock v found
  exact v.discharged atBlock found done sent

end Blood.Compiler.Ownership
