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

/-- The caller may instantiate index registers differently at every
execution of an instruction, including successive loop iterations. -/
def accesses (b : Body) (args : Arguments) (indices : Nat → Indices) (mode : Effect)
    (trace : List Op) : List Path :=
  trace.zipIdx.flatMap fun (op, k) => op.touches.filterMap fun event =>
    if event.mode = mode then event.resolve args b.binders (indices k) else none

/-- Compiler summaries bound both read and destructive traces of
actual executions, with the receiver paths already substituted. -/
theorem Reached.coverage (ran : Reached x trace pc i s) (v : Verified x duty)
    (args : Arguments) (indices : Nat → Indices) (mode : Effect) :
    Covers (x.body.claims args mode) (accesses x.body args indices mode trace) := by
  intro target member
  obtain ⟨⟨op, k⟩, seen, hit⟩ := List.mem_flatMap.mp member
  obtain ⟨event, actual, called⟩ := List.mem_filterMap.mp hit
  split at called <;> try contradiction
  rename_i same
  have inside : op ∈ trace := by
    have entry := List.mem_map_of_mem (f := Prod.fst) seen
    simpa using entry
  rw [← same]
  exact effect_covered v.effects (member_touch (ran.contains inside) actual) called

/-- Tree memory can instantiate this instruction trace with arbitrary
payload writes. Unrelated caller reads cannot change. -/
theorem Reached.protected (ran : Reached x trace pc i s) (v : Verified x duty)
    {before after : Value} {view : Path} {indices : Nat → Indices}
    (apart : avoids view (x.body.claims args .change) = true)
    (writes : ApplyWrites before (accesses x.body args indices .change trace) after) :
    after.read view = before.read view :=
  (ran.coverage v args indices .change).preserves apart writes

/-- A fact about actual store contents, with no second memory or
hypothesis about writes. It holds at every instruction boundary. -/
theorem Reached.unchanged (ran : Reached x trace pc i s)
    (param : p ∈ x.body.parameters) (localSlot : p.root = .local j)
    (no : ∀ op ∈ trace, ¬ Writes op p) :
    s.store.lookup p = some (x.body.initialCell id p) := by
  induction ran with
  | start => exact start_lookup x.body id param
  | instruction _ _ _ did ih =>
    exact advance_stable (initial_stable x.body id p) (ih fun _ mem => no _ (List.mem_append_left _ mem))
      localSlot (no _ (List.mem_append_right _ (List.mem_singleton_self _))) did
  | branch _ _ _ _ ih => exact ih no

/-- A shared parameter keeps its actual owner identity, not merely an
occupied slot with the right type. -/
theorem Reached.shared (ran : Reached x trace pc i s) (v : Verified x duty)
    (param : p ∈ x.body.parameters) (localSlot : p.root = .local j)
    (borrowed : x.body.binders[j]? = some .view) :
    s.store.lookup p = some (x.body.initialCell id p) :=
  ran.unchanged param localSlot fun _ mem =>
    no_shared_write v.effects (ran.contains mem) localSlot borrowed

/-- An unlisted component of a mutable argument is protected even
while another field is temporarily empty. -/
theorem Reached.framed (ran : Reached x trace pc i s) (v : Verified x duty)
    (kept : p ∈ x.body.retained) (localSlot : p.root = .local j)
    (apart : avoids (args j ++ p.steps.map (Step.denote values))
      (x.body.claims args .change) = true) :
    s.store.lookup p = some (x.body.initialCell id p) :=
  ran.unchanged (List.mem_filter.mp kept).1 localSlot fun _ mem =>
    no_unlisted_write v.effects (ran.contains mem) localSlot kept apart

end Blood.Compiler.Ownership
