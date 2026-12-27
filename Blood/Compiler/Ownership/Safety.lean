import Blood.Compiler.Ownership.Protection
import Blood.Compiler.Ownership.Continuity

namespace Blood.Compiler.Ownership
open Cleanup (State Action Schedule step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}
variable {x : Subject} {path : List (Step Unit)} {l : Lender} {result row : Nat}
  {exit : Moves.Exit}
variable {duty : Duties} {prior later : List Op} {mid : State}
variable {trace : List Op} {args : Arguments} {values : Indices} {touch : Touch} {target : Path}

/-- Exact alternatives at the next instruction boundary. Both branch
targets are reachable in the abstract semantics. There is no stuck or
unreachable case, and a trap is never treated as a return. -/
inductive Progress (x : Subject) (duty : Duties) (trace : List Op) (pc i : Nat) (s : State)
    (blk : Block) : Prop where
  /-- Advance on an actual operand and retain the whole invariant. -/
  | instruction {op : Op} {t : State} (hit : blk.ops[i]? = some op)
      (did : advance x s op = some t)
      (next : Reached x (trace ++ [op]) pc (i+1) t) (preserved : Invariant x.body t) :
      Progress x duty trace pc i s blk
  /-- A jump or branch has at least one successor and all are safe. -/
  | transfer (endAt : i = blk.ops.length) (ready : available blk.term s.store = true)
      (enabled : ∃ j, Next blk.term j) (all : ∀ j, Next blk.term j → Reached x trace j 0 s) :
      Progress x duty trace pc i s blk
  /-- A normal return accounts for the register, caller and schedule. -/
  | returned {result : Nat} (endAt : i = blk.ops.length) (ret : blk.term = .ret result)
      (release : Discharged x duty (.ret result) result .success s)
      (declared : x.body.temps[result]? = some x.body.result)
      (present : x.body.result < x.body.types.length) : Progress x duty trace pc i s blk
  /-- A declared failure accounts for the exact payload and cleanup. -/
  | raised {n result : Nat} {path : List Nat} {payload : Cell Place}
      (endAt : i = blk.ops.length) (tag : blk.term = .raise (n+1) result)
      (release : Discharged x duty (.raise (n+1) result) result .failure s)
      (declared : x.body.errors[n]? = some path)
      (typed : x.body.typeOf (temp result) = some (.named path false []))
      (value : Store.fetch (temp result) s.store = some payload) (owned : ErrorPayload payload) :
      Progress x duty trace pc i s blk
  /-- An explicit trap does not resume the caller. -/
  | trap (endAt : i = blk.ops.length) (explicit : blk.term = .trap) : Progress x duty trace pc i s blk

theorem Reached.dispatch (ran : Reached x trace pc blk.ops.length s)
    (v : Verified x duty) (found : x.body.blocks[pc]? = some blk) :
    Progress x duty trace pc blk.ops.length s blk := by
  obtain ⟨base, entered, done⟩ := (ran.located v).endBlock v found
  obtain ⟨typed, ready⟩ := Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp done).2
  have transfer (next : ∃ j, Next blk.term j) : Progress x duty trace pc blk.ops.length s blk :=
    .transfer rfl ready next (fun _ edge => .branch ran found ready edge)
  cases h : blk.term with
  | jump j => exact transfer ⟨j, h ▸ .jump j⟩
  | branch cond yes no => exact transfer ⟨yes, h ▸ .yes⟩
  | ret result =>
    obtain ⟨release, declared, inside⟩ := v.returned entered found done h
    exact .returned rfl h release declared inside
  | raise row result =>
    obtain ⟨release, ⟨n, path, rfl, declared, ty⟩, payload, actual, owned⟩ :=
      v.failure entered found done h
    exact .raised rfl h release declared ty actual owned
  | trap => exact .trap rfl h
  | unreachable => rw [h] at typed; contradiction

theorem Reached.progress (ran : Reached x trace pc i s) (v : Verified x duty) :
    ∃ block, x.body.blocks[pc]? = some block ∧ Progress x duty trace pc i s block := by
  obtain ⟨entry, blk, before, after, arrived, found, part, rfl, reached⟩ := ran.located v
  refine ⟨blk, found, ?_⟩
  cases after with
  | nil =>
    have endAt : before.length = blk.ops.length := by simp [part]
    rw [endAt] at ran ⊢
    exact ran.dispatch v found
  | cons op rest =>
    have hit : blk.ops[before.length]? = some op := by
      rw [part, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    obtain ⟨_, _, _, _, _, did, preserved⟩ := v.instruction arrived found part reached
    exact .instruction hit did (.instruction ran found hit did) preserved

/-- One execution simultaneously justifies the dynamic loan relation,
linear ownership, externally visible effects, protection of retained
places and every structured exit. -/
structure Sound (x : Subject) (duty : Duties) (trace : List Op) (pc i : Nat) (s : State) : Prop where
  /-- Every loan in every occupied slot still has a source. -/
  safe : Safe x.body s.store
  /-- A real borrow instruction, followed by no write to this direct lender. -/
  lifetime : ∀ {p}, Borrowed s.store p → Continuous x p trace s
  /-- The mask stack cannot contain the same save twice. -/
  masks : s.masks.Nodup
  /-- At all cuts, including temporary holes, every owner occurs once. -/
  once : ∀ p, s.ledger.count p = if p ∈ x.body.owners then 1 else 0
  /-- No destructor can receive an already consumed identity. -/
  unique : (s.history.map Cleanup.Event.input).Nodup
  /-- Consumption excludes continued ownership in any slot. -/
  spent : ∀ {p}, p ∈ s.history.map Cleanup.Event.input → p ∉ inventory s.store
  /-- Actual reads and writes stay within their claimed subtrees. -/
  covered : ∀ args indices mode,
    Covers (x.body.claims args mode) (accesses x.body args indices mode trace)
  /-- Shared parameters retain their original contents and identities. -/
  shared : ∀ {p j}, p ∈ x.body.parameters → p.root = .local j → x.body.binders[j]? = some .view →
    s.store.lookup p = some (x.body.initialCell id p)
  /-- Disjoint retained slots are unchanged at this program counter. -/
  frame : ∀ {p j} (args : Arguments) (values : Indices), p ∈ x.body.retained → p.root = .local j →
    avoids (args j ++ p.steps.map (Step.denote values)) (x.body.claims args .change) = true →
      s.store.lookup p = some (x.body.initialCell id p)
  /-- The next operation, real successor, structured exit or trap. -/
  progress : ∃ blk, x.body.blocks[pc]? = some blk ∧ Progress x duty trace pc i s blk

/-- For every finite prefix of every path, without a step bound. -/
theorem Verified.sound (v : Verified x duty) (ran : Reached x trace pc i s) :
    Sound x duty trace pc i s := by
  have inv := ran.invariant v
  exact ⟨inv.safe, ran.continuous v, inv.stack, inv.once v.layout, inv.unique v.layout,
    inv.spent v.layout, ran.coverage v, ran.shared v,
    fun _ _ => ran.framed v, ran.progress v⟩

end Blood.Compiler.Ownership
