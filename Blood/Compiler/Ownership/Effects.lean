import Blood.Compiler.Return
import Blood.Compiler.Ownership.Frame
import Blood.Compiler.Ownership.Progress

namespace Blood.Compiler.Ownership
open Cleanup (State Action Schedule step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}
variable {x : Subject} {path : List (Step Unit)} {l : Lender} {result row : Nat}
  {exit : Moves.Exit}
variable {duty : Duties} {prior later : List Op} {mid : State}
variable {args : Arguments} {values : Indices} {touch : Touch} {target : Path}

/-- Consuming calls and unwind markers only operate on temporaries.
A change to a stable formal cell must come from an ordinary operation. -/
theorem advance_stable (fixed : Stable v) (prior : s.store.lookup p = some v)
    (localSlot : p.root = .local i) (no : ¬ Writes op p)
    (ran : advance x s op = some t) : t.store.lookup p = some v := by
  obtain ⟨action, decoded, did⟩ := Option.bind_eq_some_iff.mp ran
  cases action with
  | ordinary instruction =>
    obtain rfl := ordinary_eq decoded
    obtain ⟨_, executed, rfl⟩ := Option.map_eq_some_iff.mp did
    exact execute_stable fixed prior localSlot no executed
  | push reg =>
    simp only [step] at did
    split at did <;> try contradiction
    obtain ⟨_, put, rfl⟩ := Option.map_eq_some_iff.mp did
    exact (put_lookup put).stable (local_temp localSlot reg) fixed prior
  | pop dst reg =>
    simp only [step] at did
    split at did <;> try contradiction
    split at did <;> try contradiction
    obtain ⟨⟨cell, _⟩, take, more⟩ := Option.bind_eq_some_iff.mp did
    cases cell <;> try contradiction
    obtain ⟨_, put, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    exact (put_lookup put).stable (local_temp localSlot dst) fixed
      ((take_lookup take).2.2.stable (local_temp localSlot reg) fixed prior)
  | consume dst src =>
    obtain ⟨⟨cell, _⟩, take, more⟩ := Option.bind_eq_some_iff.mp did
    cases cell <;> try contradiction
    obtain ⟨_, put, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    exact (put_lookup put).stable (local_temp localSlot dst) fixed
      ((take_lookup take).2.2.stable (local_temp localSlot src) fixed prior)

theorem member_touch (seen : op ∈ b.blocks.flatMap Block.ops) (event : touch ∈ op.touches) :
    touch ∈ b.touches := by
  obtain ⟨block, member, instr⟩ := List.mem_flatMap.mp seen
  exact List.mem_flatMap.mpr ⟨_, member, List.mem_flatMap.mpr ⟨_, instr, event⟩⟩

/-- The checker permits destructive parameter uses only for private
moves or mutable arguments. -/
theorem no_shared_write (effects : b.checkEffects = true) (seen : op ∈ b.blocks.flatMap Block.ops)
    (localSlot : p.root = .local i) (shared : b.binders[i]? = some .view) : ¬ Writes op p := by
  rintro ⟨q, hit, root, _⟩
  have event := member_touch seen hit
  have permitted := List.all_eq_true.mp (Bool.and_eq_true_iff.mp effects).2 _ event
  have valid := (List.getElem?_eq_some_iff.mp shared).choose
  have view := Option.some.inj ((List.getElem?_eq_getElem valid).symm.trans shared)
  simp [Body.checkTouch, Touch.external, root, localSlot, valid, view] at permitted

/-- The actual write would have to be covered by a declared caller
effect, even if it targets an ancestor of the slot being protected. -/
theorem no_unlisted_write (effects : b.checkEffects = true)
    (seen : op ∈ b.blocks.flatMap Block.ops) (localSlot : p.root = .local i)
    (retained : p ∈ b.retained)
    (apart : avoids (args i ++ p.steps.map (Step.denote values)) (b.claims args .change) = true) :
    ¬ Writes op p := by
  rintro ⟨q, hit, root, pre⟩
  have event := member_touch seen hit
  simp only [Body.retained, List.mem_filter, localSlot] at retained
  obtain ⟨j, owner, inside⟩ := parameter_root retained.1
  cases localSlot.symm.trans owner
  have resolved : (⟨.change, q⟩ : Touch).resolve args b.binders values =
      some (args i ++ q.steps.map (Step.denote values)) := by
    have unmoved : b.binders[i] ≠ .move := by simpa [inside] using retained.2
    simp [Touch.resolve, Touch.external, root, localSlot, inside, unmoved]
  obtain ⟨claim, declared, head⟩ := effect_covered effects event resolved
  have avoid := of_decide_eq_true (List.all_eq_true.mp apart _ declared)
  exact avoid (.inr (head.trans ((List.prefix_append_right_inj _).mpr (pre.map _))))

end Blood.Compiler.Ownership
