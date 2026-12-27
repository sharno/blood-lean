import Blood.Compiler.Ownership.Issuance
import Blood.Compiler.Ownership.Trace

namespace Blood.Compiler.Ownership
open Cleanup (State Action Schedule step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}
variable {x : Subject} {path : List (Step Unit)} {l : Lender} {result row : Nat}
  {exit : Moves.Exit}
variable {duty : Duties} {prior later : List Op} {mid : State}
variable {trace : List Op} {args : Arguments} {values : Indices} {touch : Touch} {target : Path}

/-- Include the implicit source and destination of the decoded mask
and destructor operations in the physical write set. -/
def Unmodified (p : Place) : Action → Prop
  | .ordinary instruction => Spares p instruction
  | .push reg => p ≠ temp reg
  | .pop dst reg | .consume dst reg => p ≠ temp reg ∧ p ≠ temp dst

theorem Borrowed.release {before rest after : Store Place} (live : Borrowed after p)
    (took : Store.take (temp src) before = some (v, rest))
    (put : Store.put (temp dst) .bits rest = some after) :
    (p ≠ temp src ∧ p ≠ temp dst) ∧ Keeps before after p ∧ Borrowed before p := by
  obtain ⟨other, kept, prior⟩ := live.bits put
  obtain ⟨diff, earlier⟩ := prior.taken took
  exact ⟨⟨diff, other⟩, Keeps.trans ((take_lookup took).2.2.spares diff) kept, earlier⟩

theorem Borrowed.step (live : Borrowed t.store p) (safe : Safe b s.store)
    (decoded : decode x op = some a) (allowed : permit s a = true)
    (did : Cleanup.step a s = some t) :
    Unmodified p a ∧ Keeps s.store t.store p ∧ (Borrowed s.store p ∨ Issued s.store op p) := by
  cases a with
  | ordinary instruction =>
    obtain rfl := ordinary_eq decoded
    obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp did
    exact live.execute safe allowed ran
  | push reg =>
    simp only [Cleanup.step] at did
    split at did <;> try contradiction
    obtain ⟨_, put, rfl⟩ := Option.map_eq_some_iff.mp did
    obtain ⟨other, kept, prior⟩ := live.bits put
    exact ⟨other, kept, .inl prior⟩
  | pop dst reg =>
    simp only [Cleanup.step] at did
    split at did <;> try contradiction
    split at did <;> try contradiction
    obtain ⟨⟨cell, _⟩, took, more⟩ := Option.bind_eq_some_iff.mp did
    cases cell <;> try contradiction
    obtain ⟨_, put, answer⟩ := Option.bind_eq_some_iff.mp more
    cases answer
    obtain ⟨other, kept, prior⟩ := live.release took put
    exact ⟨other, kept, .inl prior⟩
  | consume dst reg =>
    obtain ⟨⟨cell, _⟩, took, more⟩ := Option.bind_eq_some_iff.mp did
    cases cell <;> try contradiction
    obtain ⟨_, put, answer⟩ := Option.bind_eq_some_iff.mp more
    cases answer
    obtain ⟨other, kept, prior⟩ := live.release took put
    exact ⟨other, kept, .inl prior⟩

theorem Reached.checked (before : Reached x trace pc i s) (cert : Verified x duty)
    (found : x.body.blocks[pc]? = some blk) (hit : blk.ops[i]? = some op)
    (did : advance x s op = some t) : examine x s op = some t := by
  obtain ⟨_, _, _, entered, part, _, ran⟩ := (before.located cert).before found hit
  obtain ⟨_, _, tail, _⟩ := cert.cut entered found part ran
  rw [List.foldlM_cons] at tail
  obtain ⟨_, first, _⟩ := Option.bind_eq_some_iff.mp tail
  cases (executes first).symm.trans did
  exact first

/-- A live direct loan has an actual issuing instruction. Its anchor
is still the very same scalar slot or owner, and no physical write to
the lender occurred from issuance through the current instruction. -/
def Continuous (x : Subject) (p : Place) (trace : List Op) (s : State) : Prop :=
  ∃ earlier op rest pc i start blk cell,
    trace = earlier ++ op :: rest ∧ Reached x earlier pc i start ∧
    x.body.blocks[pc]? = some blk ∧ blk.ops[i]? = some op ∧
    Issued start.store op p ∧ Anchor cell ∧ start.store.lookup p = some cell ∧
    s.store.lookup p = some cell ∧
    ∀ instr ∈ op :: rest, ∃ action, decode x instr = some action ∧ Unmodified p action

/-- All paths, including paths crossing a back edge and paths through
cleanup, support an unbroken lifetime for every direct loan. -/
theorem Reached.continuous (ran : Reached x trace pc i s) (cert : Verified x duty)
    (live : Borrowed s.store p) : Continuous x p trace s := by
  induction ran with
  | start =>
    obtain ⟨_, _, hit, mem⟩ := live
    exact False.elim (no_initial_borrow (b := x.body) id hit mem)
  | branch _ _ _ _ ih => exact ih live
  | @instruction executed j k before block instr after prev found hit did ih =>
    obtain ⟨action, decoded, allowed, stepOk⟩ := examined (prev.checked cert found hit did)
    obtain ⟨other, kept, origin⟩ := live.step (prev.invariant cert).safe decoded allowed stepOk
    rcases origin with old | new
    · obtain ⟨prior, fresh, later, _, _, _, _, cell, eq, atStart, got, index, issued,
        anchor, initialCell, current, unmodified⟩ := ih old
      refine ⟨prior, fresh, later ++ [instr], _, _, _, _, cell, by simp [eq], atStart, got,
        index, issued, anchor, initialCell, kept anchor current, ?_⟩
      intro next member
      rw [← List.cons_append] at member
      rcases List.mem_append.mp member with seen | last
      · exact unmodified _ seen
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨_, decoded, other⟩
    · obtain ⟨cell, start, anchor⟩ := new.anchor
      refine ⟨executed, instr, [], j, k, before, block, cell, rfl, prev, found, hit,
        new, anchor, start, kept anchor start, ?_⟩
      intro next member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨_, decoded, other⟩

end Blood.Compiler.Ownership
