import Blood.Compiler.Own.Intervals

namespace Blood.Compiler.Own
open Overlap (Key aliases)

/-- The time fields of the path vector, separated from its immutable
keys and adjacency lists. Outside the allocated ids entries are never
accessed. The operational traversal checks this before writing. -/
structure Ledger where
  /-- The next value to store, before incrementing. -/
  clock : Nat
  /-- Prior marks, including stale results from a smaller tree. -/
  stamps : Id → Stamp

namespace Ledger

/-- Overwrite only tin. Existing tout may be stale until the pop. -/
def enter (s : Ledger) (id : Id) : Ledger :=
  ⟨s.clock + 1, fun i =>
    if i = id then { s.stamps i with enter := s.clock } else s.stamps i⟩

/-- Overwrite only tout. -/
def leave (s : Ledger) (id : Id) : Ledger :=
  ⟨s.clock + 1, fun i =>
    if i = id then { s.stamps i with leave := s.clock } else s.stamps i⟩

theorem enter_other (s : Ledger) {i id : Id} (ne : i ≠ id) :
    (s.enter id).stamps i = s.stamps i := ite_eq_right ne

theorem leave_other (s : Ledger) {i id : Id} (ne : i ≠ id) :
    (s.leave id).stamps i = s.stamps i := ite_eq_right ne

end Ledger

namespace Forest

/-- Recursive specification of the writes. The executable procedure
below uses a stack of cursors instead of descending recursively. -/
def walk : Forest → Ledger → Ledger
  | .nil, s => s
  | .cons n sub rest, s => rest.walk ((sub.walk (s.enter n.id)).leave n.id)

/-- The exact order of discovery. -/
def ids (f : Forest) : List Id := f.nodes.map Node.id

@[simp] theorem ids_cons (n : Node) (sub rest : Forest) :
    (cons n sub rest).ids = n.id :: sub.ids ++ rest.ids := by
  simp [ids, nodes]

theorem clock_walk (f : Forest) (s : Ledger) : (f.walk s).clock = s.clock + f.ticks := by
  induction f generalizing s with
  | nil => rfl
  | cons n sub rest ih il =>
    rw [walk, il, ticks]
    change (sub.walk (s.enter n.id)).clock + 1 + rest.ticks = _
    rw [ih]
    change s.clock + 1 + sub.ticks + 1 + rest.ticks = _
    omega

theorem untouched {f : Forest} {i : Id} (absent : i ∉ f.ids) (s : Ledger) :
    (f.walk s).stamps i = s.stamps i := by
  induction f generalizing s with
  | nil => rfl
  | cons n sub rest ih il =>
    simp only [ids_cons, List.mem_append, List.mem_cons, not_or] at absent
    obtain ⟨⟨other, subabsent⟩, restabsent⟩ := absent
    rw [walk, il restabsent, Ledger.leave_other _ other, ih subabsent, Ledger.enter_other _ other]

theorem id_mem {f : Forest} {t : Nat} {v : Visit} (h : v ∈ f.number t) : v.node.id ∈ f.ids :=
  List.mem_map_of_mem (visited h)

/-- The recursive write semantics implements the previous closed-form
specification, even if the input contains arbitrary stale times. -/
theorem walk_exact {f : Forest} (distinct : f.ids.Nodup) (s : Ledger)
    {v : Visit} (h : v ∈ f.number s.clock) : (f.walk s).stamps v.node.id = v.stamp := by
  induction f generalizing s with
  | nil => cases h
  | cons n sub rest ih il =>
    rw [walk]
    rw [ids_cons, List.cons_append, List.nodup_cons, List.nodup_append] at distinct
    obtain ⟨fresh, subIds, restIds, apart⟩ := distinct
    simp only [List.mem_append, not_or] at fresh
    simp only [number, List.mem_cons, List.mem_append] at h
    rcases h with rfl | inner | later
    · rw [untouched fresh.2]
      let middle := sub.walk (s.enter n.id)
      change (middle.leave n.id).stamps n.id = ⟨s.clock, s.clock + 1 + sub.ticks⟩
      have start : middle.stamps n.id = (s.enter n.id).stamps n.id := untouched fresh.1 _
      have finish : middle.clock = s.clock + 1 + sub.ticks := clock_walk _ _
      simp [Ledger.leave, start, finish, Ledger.enter]
    · have member := id_mem inner
      have absent : v.node.id ∉ rest.ids := fun h => apart _ member _ h rfl
      have ne : v.node.id ≠ n.id := fun eq => fresh.1 (eq ▸ member)
      rw [untouched absent, Ledger.leave_other _ ne]
      exact ih subIds (s.enter n.id) inner
    · apply il restIds
      change v ∈ rest.number ((sub.walk (s.enter n.id)).clock + 1)
      rw [clock_walk]
      exact later

end Forest

end Blood.Compiler.Own
