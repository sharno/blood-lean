import Blood.Prove.Blocks.Worklist

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Query

/-- Invariant true even midway through a predecessor loop. In particular,
membership in the output and having the current stamp are equivalent at
every physical position, including spare capacity. -/
structure Frontier (g : Query) (tag : UInt32) (s : Scratch) : Prop where
  /-- Cell values stay below the exclusive next epoch. -/
  ready : s.stamps.Ready
  /-- Every vertex has an addressable stamp. -/
  room : g.count ≤ s.stamps.cells.length
  /-- The mark can be written without violating the epoch invariant. -/
  current : tag.toNat < s.stamps.epoch.toNat
  /-- The stamp table is an exact membership test. -/
  exact : ∀ i : Nat, s.stamps.cells[i]? = some tag ↔ i ∈ s.nodes
  /-- Discover each vertex at most once. -/
  once : s.nodes.Nodup
  /-- A pending block is present at most once on the stack. -/
  unique : s.stack.Nodup
  /-- Only previously marked vertices can be popped. -/
  pending : s.stack ⊆ s.nodes
  /-- No extraneous vertices have been discovered. -/
  sound : ∀ v ∈ s.nodes, g.Between v

/-- During one scan only newly discovered nodes may enter the stack.
Their number equals the number added to the output. -/
structure Growth (s t : Scratch) : Prop where
  /-- Previously discovered vertices are never forgotten. -/
  nodes : s.nodes ⊆ t.nodes
  /-- A vertex which has finished at the end was already finished. -/
  done : ∀ v ∈ t.nodes, v ∉ t.stack → v ∈ s.nodes ∧ v ∉ s.stack
  /-- Exactly one push per new output entry. -/
  balance : t.nodes.length + s.stack.length = s.nodes.length + t.stack.length

variable {g : Query} {tag : UInt32} {s t u : Scratch} {v : Nat}

theorem Growth.refl (s : Scratch) : Growth s s :=
  ⟨fun _ h => h, fun _ h k => ⟨h, k⟩, rfl⟩

theorem Growth.trans (left : Growth s t) (right : Growth t u) : Growth s u := by
  refine ⟨fun _ h => right.nodes (left.nodes h), ?_, ?_⟩
  · intro v h k
    obtain ⟨a, b⟩ := right.done v h k
    exact left.done v a b
  · have := left.balance
    have := right.balance
    omega

theorem Frontier.initial {st : Stamps} (ok : Stamps.Issued g.count tag st) :
    Frontier g tag ⟨st, [], []⟩ :=
  ⟨ok.toReady, ok.room, ok.next, fun i => by simp [ok.unused i],
    .nil, .nil, fun _ h => h, fun v h => by cases h⟩

theorem Frontier.bounds (front : Frontier g tag s) (valid : g.Valid) :
    s.stack.length ≤ s.nodes.length ∧ s.nodes.length ≤ g.count := by
  refine ⟨front.unique.length_le_of_subset front.pending, ?_⟩
  have all : s.nodes ⊆ List.range g.count := fun i h =>
    List.mem_range.mpr ((front.sound i h).bound valid)
  simpa only [List.length_range] using front.once.length_le_of_subset all

theorem Frontier.pop {st : Stamps} {rest nodes : List Nat}
    (front : Frontier g tag ⟨st, rest ++ [v], nodes⟩) :
    Frontier g tag ⟨st, rest, nodes⟩ := by
  refine ⟨front.ready, front.room, front.current, front.exact, front.once,
    (List.nodup_append.mp front.unique).1, ?_, front.sound⟩
  exact fun _ h => front.pending (List.mem_append_left _ h)

theorem Frontier.space (front : Frontier g tag s) (valid : g.Valid)
    (absent : v ∉ s.nodes) (bound : v < g.count) :
    s.nodes.length + 1 ≤ g.count := by
  have all : v :: s.nodes ⊆ List.range g.count := by
    intro x h
    rcases List.mem_cons.mp h with eq | inside
    · exact List.mem_range.mpr (eq ▸ bound)
    · exact List.mem_range.mpr ((front.sound x inside).bound valid)
  have nodup := List.nodup_cons.mpr ⟨absent, front.once⟩
  simpa using nodup.length_le_of_subset all

theorem append_new {xs : List Nat} (ok : xs.Nodup) (fresh : v ∉ xs) : (xs ++ [v]).Nodup := by
  refine List.nodup_append.mpr ⟨ok, by simp, ?_⟩
  intro a h b k
  obtain rfl := List.mem_singleton.mp k
  exact fun eq => fresh (eq ▸ h)

theorem Frontier.discover (front : Frontier g tag s) (valid : g.Valid)
    (path : g.Between v) (fresh : v ∉ s.nodes) :
    ∃ t, s.discover v tag = some t ∧ g.Frontier tag t ∧ Growth s t ∧ v ∈ t.nodes := by
  have bound := path.bound valid
  have idx := Nat.lt_of_lt_of_le bound front.room
  have size := front.space valid fresh bound
  have small := valid.fits
  have work := (front.bounds valid).1
  let cells := s.stamps.cells.set v tag
  let st := { s.stamps with cells }
  let t := Scratch.mk st (s.stack ++ [v]) (s.nodes ++ [v])
  have set : s.stamps.set v tag = some st := ite_eq_left idx
  refine ⟨t, ?_, ?_, ?_, by simp [t]⟩
  · have a : s.stack.length + 1 < 2^64 := by omega
    have b : s.nodes.length + 1 < 2^64 := by omega
    simp [Scratch.discover, set, guard, a, b, t]
  · refine ⟨front.ready.after_set front.current set,
      by simpa [t, st, cells] using front.room, front.current, ?_,
      append_new front.once fresh, append_new front.unique (fun h => fresh (front.pending h)), ?_, ?_⟩
    · intro i
      simp only [t, st, cells, List.getElem?_set, idx, ↓reduceIte, List.mem_append,
        List.mem_singleton]
      split
      · subst i; simp
      · rename_i diff
        simp only [front.exact, Ne.symm diff, or_false]
    · intro x inside
      rcases List.mem_append.mp inside with old | last
      · exact List.mem_append_left _ (front.pending old)
      · exact List.mem_append_right _ last
    · intro x inside
      rcases List.mem_append.mp inside with old | last
      · exact front.sound x old
      · exact List.mem_singleton.mp last ▸ path
  · refine ⟨fun _ h => List.mem_append_left _ h, ?_, ?_⟩
    · intro x inside outside
      simp only [t, List.mem_append, List.mem_singleton] at inside outside
      grind
    · simp only [t, List.length_append]
      omega

end Query

end Blood.Prove.Blocks
