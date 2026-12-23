import Blood.Compiler.Own.Intern.Pool

namespace Blood.Compiler.Own
open Overlap (Key aliases)
namespace Intern

/-- Stable path identity, including the exact root block retained on
the first insertion. Child vectors may grow. -/
def stores (t : Pool) (i : Id) (a : Address) : Prop := t.cells[i.index]?.map Cell.addr = some a

/-- Growth preserves all prior indices. -/
structure Keeps (before after : Pool) : Prop where
  /-- No shrinkage. -/
  size : before.cells.length ≤ after.cells.length
  /-- No reassignment of prior ids. -/
  keep : ∀ {i a}, stores before i a → stores after i a

/-- A path result together with all the invariants for the next call. -/
structure Correct (before : Pool) (result : Found) (p : PathKey) : Prop where
  /-- A valid table and index for further operations. -/
  well : Well result.pool
  /-- The intended key is at the returned id. -/
  found : atId result.pool.cells result.id = some p
  /-- Other clients can continue to use previously returned ids. -/
  stable : Keeps before result.pool

variable {t u v : Pool} {i : Id} {a : Address} {p : PathKey}

theorem stores.key_eq (h : stores t i a) : atId t.cells i = some (key a) := by
  obtain ⟨c, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [atId, hit]

theorem Keeps.refl (t : Pool) : Keeps t t := ⟨Nat.le_refl _, fun x => x⟩

theorem Keeps.trans (l : Keeps t u) (r : Keeps u v) : Keeps t v :=
  ⟨Nat.le_trans l.size r.size, fun h => r.keep (l.keep h)⟩

theorem Keeps.retain (more : Keeps t u) (h : atId t.cells i = some p) :
    atId u.cells i = some p := by
  obtain ⟨c, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (more.keep (a := c.addr) (i := i) (by simp [stores, hit])).key_eq

theorem Well.empty : Well Pool.empty := ⟨Layout.empty, Indexed.empty⟩

/-- A miss implies freshness of the actual stored address, even with
the coarser arena key. -/
theorem Well.fresh (ok : Well t) {q : Request} (target : q.target t.cells = some (key a))
    (miss : t.lookup q = none) : ∀ c ∈ t.cells, c.addr ≠ a := by
  intro c h eq
  obtain ⟨idx, read⟩ := List.mem_iff_getElem?.mp h
  apply ok.index.absent target miss ⟨idx⟩
  simp [atId, read, eq]

theorem Well.root (ok : Well t) (r : Root) :
    Correct t (t.root r) ⟨base r, []⟩ := by
  unfold Pool.root
  dsimp only
  have target : (Request.root (base r)).target t.cells = some (key ⟨r, []⟩) := rfl
  cases outcome : t.lookup (.root (base r)) with
  | some id => exact ⟨ok, ok.index.hit target outcome, .refl _⟩
  | none =>
    have more := added_append (d := t.cells) (e := t.cells) (fun _ => rfl) rfl ⟨r, []⟩
    have okIndex := ok.index.grow target outcome more
    have okLayout := ok.layout.root (ok.fresh target outcome) rfl
    refine ⟨⟨okLayout, okIndex⟩, more.last, ⟨by simp, ?_⟩⟩
    intro j b prev
    obtain ⟨c, found, rfl⟩ := Option.map_eq_some_iff.mp prev
    have bound := (List.getElem?_eq_some_iff.mp found).choose
    simp [stores, List.getElem?_append_left bound, found]

/-- A successful parent lookup always produces a child. No existing
index is invalidated when the adjacency list of the parent changes. -/
theorem Well.child (ok : Well t) (parent : atId t.cells i = some p) (x : Key) :
    ∃ result, t.child i x = some result ∧ Correct t result (p.child x) := by
  obtain ⟨c, read, rfl⟩ := Option.map_eq_some_iff.mp parent
  have target : (Request.child i x).target t.cells = some (key (c.addr.project x)) := by
    simp [Request.target, atId, read]
    rfl
  cases outcome : t.lookup (.child i x) with
  | some id =>
    exact ⟨⟨t, id⟩, by simp [Pool.child, outcome], ok, ok.index.hit target outcome, .refl _⟩
  | none =>
    have growth := added_attach read x
    have okIndex := ok.index.grow target outcome growth
    have okLayout := ok.layout.child read (attach_graft read x) (attach_length _ _ _ _)
      (ok.fresh target outcome)
    let next : Pool := ⟨attach t.cells i c x, t.roots,
      insert t.lookup (.child i x) (nextId t.cells)⟩
    refine ⟨⟨next, nextId t.cells⟩, ?_, ⟨okLayout, okIndex⟩, growth.last, ⟨?_, ?_⟩⟩
    · simp [Pool.child, outcome, read, next]
    · simp [next, attach_length]
    · intro j b prev
      obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp prev
      have bound := (List.getElem?_eq_some_iff.mp found).choose
      by_cases same : j = i
      · subst j
        have eq := Option.some.inj (read.symm.trans found)
        subst old
        have set := (attach_graft read x).extendsParent c.children read
        simp [stores, next, set]
      · have unchanged := (attach_graft read x).unchanged j bound same
        simp [stores, next, unchanged, found]

end Intern
end Blood.Compiler.Own
