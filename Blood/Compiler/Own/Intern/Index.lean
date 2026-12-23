import Blood.Compiler.Own.Intern.Layout

namespace Blood.Compiler.Own
open Overlap (Key aliases)
namespace Intern

/-- The source has two vectors and one arena slot. All arena requests
use the one slot, regardless of the block tag in the input graph. -/
inductive Base where
  /-- Ordinal in local_roots. -/
  | local (ordinal : Nat)
  /-- Ordinal in temp_roots. -/
  | temp (ordinal : Nat)
  /-- The single arena_root field. -/
  | arena
deriving DecidableEq

/-- Distinguish storage objects exactly as the root cache does. -/
def base : Root → Base
  | .local i => .local i
  | .temp i => .temp i
  | .arena _ => .arena

/-- Equality of complete keys should be equivalent to equality of
returned ids. This is different from possible aliasing. -/
structure PathKey where
  /-- Root used by the cache. -/
  object : Base
  /-- Index-independent steps. -/
  steps : List Key
deriving DecidableEq

/-- Canonical key of a stored or requested path. -/
def key (a : Address) : PathKey := ⟨base a.root, a.steps⟩

/-- A single additional projection. -/
def PathKey.child (p : PathKey) (x : Key) : PathKey := ⟨p.object, p.steps ++ [x]⟩

theorem PathKey.child_inj {p q : PathKey} {x y : Key} (eq : p.child x = q.child y) :
    p = q ∧ x = y := by
  obtain ⟨obj, steps⟩ := PathKey.mk.inj eq
  obtain ⟨left, right⟩ := List.append_inj' steps rfl
  exact ⟨congr (congrArg PathKey.mk obj) left, (List.cons.inj right).1⟩

theorem PathKey.child_ne (p : PathKey) (x : Key) : p.child x ≠ p := by
  intro h
  have longer := congrArg (fun a => a.steps.length) h
  simp [child] at longer

/-- Read the canonical key at a dense path index. -/
def atId (d : Table) (i : Id) : Option PathKey := d[i.index]?.map fun c => key c.addr

/-- Two disjoint kinds of keys for one lookup interface. -/
inductive Request where
  /-- One of the three root tables. -/
  | root (object : Base)
  /-- OwnStepKey, with a stable index of an existing parent. -/
  | child (parent : Id) (step : Key)
deriving DecidableEq

/-- The complete path represented by a cache key. A bad parent yields
no target. -/
def Request.target (d : Table) : Request → Option PathKey
  | .root b => some ⟨b, []⟩
  | .child i x => (atId d i).map fun p => p.child x

/-- Map and root-slot semantics. Reads before the last insertion are
unaffected unless they use exactly the same key. -/
abbrev Index := Request → Option Id

/-- A single cache insertion. -/
def insert (lookup : Index) (q : Request) (fresh : Id) : Index :=
  fun k => if k = q then some fresh else lookup k

/-- Agreement between physical path slots and both types of index. -/
structure Indexed (d : Table) (lookup : Index) : Prop where
  /-- No distinct slots store the same canonical path. -/
  unique : ∀ {i j p}, atId d i = some p → atId d j = some p → i = j
  /-- Every nonempty key has a stored immediate predecessor. -/
  closed : ∀ {i p x}, atId d i = some (PathKey.child p x) → ∃ up, atId d up = some p
  /-- Lookup is exact in both directions, including absent parents. -/
  exactIndex : ∀ q i, lookup q = some i ↔
    ∃ p, q.target d = some p ∧ atId d i = some p

namespace Indexed

variable {d : Table} {lookup : Index} {q r : Request} {p : PathKey} {i : Id}

theorem empty : Indexed [] (fun _ => none) := by
  constructor
  · simp [atId]
  · simp [atId]
  · simp [atId]

theorem target_inj (ok : Indexed d lookup) (left : q.target d = some p)
    (right : r.target d = some p) : q = r := by
  cases q <;> cases r <;>
    simp only [Request.target, Option.some.injEq, Option.map_eq_some_iff] at left right
  · exact congrArg Request.root (PathKey.mk.inj (left.trans right.symm)).1
  · obtain ⟨_, _, eq⟩ := right
    have := (PathKey.mk.inj (eq.trans left.symm)).2
    simp at this
  · obtain ⟨_, _, eq⟩ := left
    have := (PathKey.mk.inj (eq.trans right.symm)).2
    simp at this
  · obtain ⟨a, ha, l⟩ := left
    obtain ⟨b, hb, r⟩ := right
    obtain ⟨rfl, rfl⟩ := PathKey.child_inj (l.trans r.symm)
    rw [ok.unique ha hb]

theorem hit (ok : Indexed d lookup) (target : q.target d = some p)
    (found : lookup q = some i) : atId d i = some p := by
  obtain ⟨v, eq, result⟩ := (ok.exactIndex q i).mp found
  exact result.trans (eq.symm.trans target)

theorem absent (ok : Indexed d lookup) (target : q.target d = some p)
    (missing : lookup q = none) (i : Id) : atId d i ≠ some p := by
  intro h
  have got := (ok.exactIndex q i).mpr ⟨p, target, h⟩
  rw [missing] at got
  contradiction

end Indexed
end Intern
end Blood.Compiler.Own
