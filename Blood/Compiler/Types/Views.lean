import Blood.Compiler.Types.Floyd
import Blood.Compiler.Types.Inline

/-! Remove leading shared references for read comparison. The successor
of a view is its child, even when that link is malformed. Other heads and
absent rows stop the walk and are distinguished at the terminal lookup. -/
namespace Blood.Compiler.Types.Views
open Floyd

/-- Ignore every edge except the element of a shared view. -/
def link (table : List Ty) (i : Nat) : Option Nat :=
  match table[i]? with
  | some (.view j) => some j
  | none | some .unit | some .never | some .bool | some (.int ..) | some (.float _) |
    some .text | some (.named ..) | some (.param _) | some (.slice _) | some (.array ..) |
    some (.tuple _) | some (.simd ..) | some (.buf _) | some (.fn ..) | some (.closure ..) |
    some (.mut _) | some (.variant ..) | some (.infer _) => none

variable {table : List Ty} {x y z : Nat}

theorem link_iff : link table x = some y ↔ table[x]? = some (.view y) := by
  unfold link
  split <;> simp_all

theorem live_iff : link table x ≠ none ↔ ∃ y, table[x]? = some (.view y) := by
  simp only [← link_iff, ← Option.isSome_iff_exists, Option.isSome_iff_ne_none]

theorem capacity (table : List Ty) : Bounded (link table) table.length := by
  intro i h
  obtain ⟨_, atId⟩ := live_iff.mp h
  exact (List.getElem?_eq_some_iff.mp atId).choose

/-- A finite path of view edges ending at a concrete non-view node. -/
inductive Base (table : List Ty) : Nat → Nat → Prop where
  /-- The current node is a present non-view head. -/
  | here {i : Nat} : i < table.length → link table i = none → Base table i i
  /-- Peel exactly one view and continue. -/
  | next {i j k : Nat} : table[i]? = some (.view j) → Base table j k → Base table i k

/-- The walk has no terminal node, even after arbitrarily many steps. -/
def Forever (table : List Ty) (i : Nat) : Prop :=
  ∀ n, ∃ j, table[point (link table) i n]? = some (.view j)

/-- The model returns the ordinal of a missing row for a malformed walk. -/
inductive Tip where
  /-- Non-view type. -/
  | base (i : Nat)
  /-- A pure view cycle. -/
  | cycle
  /-- First missing row. -/
  | malformed (i : Nat)
deriving DecidableEq

/-- Interpret a stopped cursor only after checking the final row. -/
def tip (table : List Ty) : Floyd.End → Tip
  | .cycle => .cycle
  | .stop i => if i < table.length then .base i else .malformed i

/-- Sixteen inline steps, then two cursors. -/
def peel (table : List Ty) (i : Nat) : Option Tip :=
  (Floyd.peel (link table) table.length 16 i).map (tip table)

theorem base_iff : Base table x z ↔ Reaches (link table) x (.stop z) ∧ z < table.length := by
  constructor
  · intro h
    induction h with
    | here valid stop => exact ⟨⟨0, rfl, stop⟩, valid⟩
    | next edge _ ih => exact ⟨prepend (link_iff.mpr edge) ih.1, ih.2⟩
  · rintro ⟨⟨n, pos, stop⟩, bound⟩
    induction n generalizing x with
    | zero =>
      change x = z at pos
      rw [pos]
      exact .here bound stop
    | succ n ih =>
      cases e : link table x with
      | none =>
        have eq : point (link table) x (n + 1) = x :=
          stationary (i := 0) (x := x) e (Nat.zero_le _)
        rw [eq] at pos
        rw [pos]
        exact .here bound stop
      | some y =>
        rw [point_step e] at pos
        exact .next (link_iff.mp e) (ih pos)

theorem forever_iff : Forever table x ↔ Reaches (link table) x .cycle := by
  simp only [Forever, Reaches, live_iff]

/-- Floyd's result distinguishes a finite peel, an infinite sequence of
views, and a chain ending at a missing row. -/
theorem peel_spec (table : List Ty) (x : Nat) :
    (∀ z, peel table x = some (.base z) ↔ Base table x z) ∧
    (peel table x = some .cycle ↔ Forever table x) ∧
    (∀ z, peel table x = some (.malformed z) ↔
      (∃ n, point (link table) x n = z) ∧ table.length ≤ z) := by
  have stop : ∀ z, table.length ≤ z → link table z = none := by
    intro z h
    simp [link, List.getElem?_eq_none h]
  simp only [peel, Option.map_eq_some_iff, peel_iff (capacity table), base_iff, forever_iff]
  refine ⟨fun z => ?_, ?_, fun z => ?_⟩
  · constructor
    · rintro ⟨u, h, eq⟩
      cases u with
      | cycle => contradiction
      | stop i =>
        rw [tip] at eq
        split at eq <;> cases eq
        exact ⟨h, by assumption⟩
    · rintro ⟨h, lt⟩
      exact ⟨.stop z, h, by simp [tip, lt]⟩
  · constructor
    · rintro ⟨u, h, eq⟩
      cases u with
      | cycle => exact h
      | stop i => rw [tip] at eq; split at eq <;> contradiction
    · exact fun h => ⟨.cycle, h, rfl⟩
  · constructor
    · rintro ⟨u, h, eq⟩
      cases u with
      | cycle => contradiction
      | stop i =>
        rw [tip] at eq
        split at eq <;> cases eq
        obtain ⟨k, whereAt, _⟩ := h
        exact ⟨⟨k, whereAt⟩, by omega⟩
    · rintro ⟨⟨k, eq⟩, ge⟩
      exact ⟨.stop z, ⟨k, eq, stop z ge⟩, by simp [tip, Nat.not_lt.mpr ge]⟩

end Blood.Compiler.Types.Views
