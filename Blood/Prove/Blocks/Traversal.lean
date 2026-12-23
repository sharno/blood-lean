import Blood.Prove.Blocks.Execute
import Blood.Prove.Blocks.Checked

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Query

/-- Exact set specification of dom_between_with. The Ready field
inherited from Frontier makes this a reusable postcondition. -/
structure Complete (g : Query) (tag : UInt32) (out : Scratch) : Prop
    extends Frontier g tag out where
  /-- No blocks remain to be explored. -/
  idle : out.stack = []
  /-- Discovery order is left to the executable program. -/
  found : ∀ v, v ∈ out.nodes ↔ g.Between v

variable {g : Query} {tag : UInt32} {st : Stamps} {s : Scratch}

theorem Complete.marked (post : g.Complete tag s) (i : Nat) :
    s.stamps.cells[i]? = some tag ↔ g.Between i :=
  (post.exact i).trans (post.found i)

theorem Complete.excludes (post : g.Complete tag s) {i : Nat} (stop : g.stop = some i) :
    i ∉ s.nodes ∧ s.stamps.cells[i]? ≠ some tag :=
  ⟨fun seen => (post.sound _ seen).not_stop stop,
   fun hit => ((post.marked i).mp hit).not_stop stop⟩

theorem start_correct (valid : g.Valid) (issued : Stamps.Issued g.count tag st) :
    ∃ t, g.Complete tag t ∧ ∀ fuel, g.start tag fuel st =
      if t.nodes.length ≤ fuel then some t else none := by
  by_cases invalid : g.target ≥ g.count
  · refine ⟨⟨st, [], []⟩, ⟨.initial issued, rfl, ?_⟩, ?_⟩
    · intro v
      exact ⟨fun h => (nomatch h), fun h => absurd h.target_in_range (Nat.not_lt_of_ge invalid)⟩
    · intro fuel
      simp [start, invalid]
  obtain ⟨u, scan, inv, zero⟩ := Frontier.seed issued valid (by omega)
  obtain ⟨t, post, idle, _, cost⟩ :=
    inv.cost valid (bound := g.count) (Nat.le_add_left ..)
  refine ⟨t, ⟨post.toFrontier, idle, post.done idle⟩, ?_⟩
  intro fuel
  simp only [start, invalid, ↓reduceIte, scan, Option.bind_eq_bind, Option.bind_some,
    cost, zero, Nat.zero_add]

theorem run_correct {ops : Ops} (valid : g.Valid) (ready : s.stamps.Ready)
    (fresh : Stamps.Allocates ops.reserve) :
    ∃ tag t, g.Complete tag t ∧ ∀ fuel, g.run ops fuel s =
      if t.nodes.length ≤ fuel then some (tag, t) else none := by
  have issued := fresh s.stamps g.count ready valid.fits
  obtain ⟨t, post, cost⟩ := start_correct valid issued
  refine ⟨_, t, post, ?_⟩
  intro fuel
  unfold run
  generalize ops.reserve s.stamps g.count = pair at cost ⊢
  obtain ⟨k, table⟩ := pair
  dsimp only at cost ⊢
  rw [cost]
  split <;> rfl

end Query

namespace Between

/-- Total correctness for a checked source file, including exact
control-flow cost, and preserving every immutable argument. -/
theorem correct {text : String} {ops : Ops} {g : Query} {s : Scratch}
    (source : Surface.parse text = some (program.declaration "dom_between_with"))
    (valid : g.Valid) (ready : s.stamps.Ready) (fresh : Stamps.Allocates ops.reserve) :
    ∃ tag t, g.Complete tag t ∧ t.nodes.length ≤ g.count ∧
      ∀ fuel, program.checked "dom_between_with" text ops fuel (inputs g s) =
        if t.nodes.length ≤ fuel then some (tag, inputs g t) else none := by
  obtain ⟨tag, t, post, cost⟩ := Query.run_correct valid ready fresh
  refine ⟨tag, t, post, (post.bounds valid).2, ?_⟩
  intro fuel
  rw [Body.checked_eq source, run_eq, cost]
  split <;> rfl

end Between

end Blood.Prove.Blocks
