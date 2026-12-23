import Blood.Compiler.Own.Flow.Lookup

namespace Blood.Compiler.Own.Flow
open Overlap (Key)
open Raw (State)
open Intern (atId PathKey key base)

/-- All variants of the per-path ownership classification. -/
inductive Handle where
  /-- An ordinary value, also the out-of-range default. -/
  | storage
  /-- A read-only reference. -/
  | view
  /-- An exclusive reference. -/
  | mut
  /-- A slice handle. -/
  | slice
  /-- A closure or function. -/
  | callable
deriving DecidableEq

/-- The two upward walks test different kinds of handles. -/
inductive Test where
  /-- Any read-only, exclusive or slice handle. -/
  | reference
  /-- A view specifically. -/
  | view

/-- Neither storage nor a callable is a reference in this classification. -/
def Test.accept : Test → Handle → Bool
  | .reference, .view | .reference, .mut | .reference, .slice => true
  | .reference, .storage | .reference, .callable => false
  | .view, h => decide (h = .view)

/-- The projection of BodyDomains used by these queries. -/
structure Domains where
  /-- The path table at the time of the query. -/
  tree : State
  /-- Independently supplied handle classifications by path id. -/
  handles : List Handle

/-- When a path has not been classified yet it counts as ordinary storage. -/
def Domains.handle (d : Domains) (i : Id) : Handle :=
  d.handles[i.index]?.getD .storage

/-- Missing table access fails. The absence of a parent at a root
is a successful read with an empty optional result. -/
def Domains.parent (d : Domains) (i : Id) : Option (Option Id) :=
  d.tree.paths[i.index]?.map Raw.Path.up

/-- The strict prefix relation is on the stored address, including
the root, independent of height, discovery order or physical layout. -/
def Above (d : Domains) (test : Test) (a : Address) : Prop :=
  ∃ (j : Id) (q : Raw.Path), d.tree.paths[j.index]? = some q ∧
    q.addr.Above a ∧ test.accept (d.handle j) = true

/-- A successful scan stops at the first matching ancestor.
The starting path is deliberately not tested. -/
def climb (d : Domains) (test : Test) : Nat → Option Id → Option Bool
  | _, none => some false
  | 0, some _ => none
  | n+1, some j => do
    if test.accept (d.handle j) then return true
    climb d test n (← d.parent j)

/-- The initial read is outside the loop, before the budget is tested. -/
def behind (d : Domains) (test : Test) (i : Id) : Option Bool :=
  (d.parent i).bind (climb d test d.tree.paths.length)

variable {d : Domains} {i j : Id} {p q : Raw.Path} {a b : Address} {x : Key}

theorem strict_project : a.Above (b.project x) ↔ a.Covers b := by
  have parent := b.above_project x
  constructor
  · intro h
    rcases (h.1.linear parent.1) with short | long
    · exact short
    have len := h.1.2.length_le
    have lt : a.steps.length < (b.project x).steps.length := by
      apply Nat.lt_of_le_of_ne len
      intro eq
      exact h.2 ⟨h.1.1.symm, by rw [h.1.2.eq_of_length eq]; exact List.prefix_refl _⟩
    simp [Address.project] at lt
    have same := long.2.eq_of_length_le (Nat.le_of_lt_succ lt)
    exact ⟨long.1.symm, by rw [same]; exact List.prefix_refl _⟩
  · intro h
    exact ⟨h.trans parent.1, fun down => parent.2 (down.trans h)⟩

theorem no_above (test : Test) (empty : p.steps = []) : ¬ Above d test p.addr := by
  rintro ⟨j, q, _, h, _⟩
  exact h.2 ⟨h.1.1.symm, by simp [Raw.Path.addr, empty]⟩

theorem same_id (ok : Ready d.tree) (first : d.tree.paths[i.index]? = some p)
    (second : d.tree.paths[j.index]? = some q) (eq : p.addr = q.addr) : i = j := by
  have l := ok.row first
  rw [eq] at l
  exact ok.index.unique l (ok.row second)

/-- Each immediate edge turns the strict-ancestor query into an
ordinary disjunction at the parent. -/
theorem above_project (ok : Ready d.tree) (test : Test) (row : d.tree.paths[i.index]? = some p)
    (x : Key) : Above d test (p.addr.project x) ↔
      test.accept (d.handle i) = true ∨ Above d test p.addr := by
  constructor
  · rintro ⟨j, q, got, h, yes⟩
    have sub := strict_project.mp h
    by_cases back : p.addr.Covers q.addr
    · rw [same_id ok row got (back.antisymm sub)]
      exact .inl yes
    · exact .inr ⟨j, q, got, ⟨sub, back⟩, yes⟩
  · rintro (yes | ⟨j, q, got, h, yes⟩)
    · exact ⟨i, p, row, Address.above_project _ _, yes⟩
    · exact ⟨j, q, got, strict_project.mpr h.1, yes⟩

end Blood.Compiler.Own.Flow
