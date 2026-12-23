import Blood.Compiler.Own.Vacancies.Program.Execute
import Blood.Compiler.Own.Intervals

/-! The slot comparator observes a dense path id and a packed index vector.
The specification compares ordinary projection chains with a value name at
each element step. No distinction among value names implies disjointness. -/

namespace Blood.Compiler.Own.Vacancies

variable {e : Export} {m : List ValueId} {p q : Nat} {a b : Binding} {s t : Slot}

/-- Checked tables have no two physical ids for one stored address. -/
theorem cell_identity (ok : e.Checked) {i j : Id} {x y : Cell}
    (left : e.cells[i.index]? = some x) (right : e.cells[j.index]? = some y) :
    i = j ↔ x.addr = y.addr := by
  constructor
  · rintro rfl
    rw [left] at right
    cases right
    rfl
  · intro eq
    obtain ⟨f, _, valid⟩ := ok.layout
    obtain ⟨l, hl, nl, _⟩ := valid.lookup (valid.completes Export.blank) left
    obtain ⟨r, hr, nr, _⟩ := valid.lookup (valid.completes Export.blank) right
    have same := Forest.unique_address valid.shape hl hr (by rw [nl, nr]; exact eq)
    exact congrArg Node.id (nl.symm.trans ((congrArg Visit.node same).trans nr))

/-- Substitute at each index without dropping the intervening projections.
Missing entries and empty sequences give different results. -/
def number (m : List ValueId) : List (Step Nat) → Option (List (Step ValueId))
  | [] => some []
  | .field i :: xs => (.field i :: ·) <$> number m xs
  | .payload v i :: xs => (.payload v i :: ·) <$> number m xs
  | .deref :: xs => (.deref :: ·) <$> number m xs
  | .unionField i :: xs => (.unionField i :: ·) <$> number m xs
  | .index i :: xs => do
    let v ← m[i]?
    return .index v :: (← number m xs)

/-- The names that occur at element positions in a numbered path. -/
def values : List (Step ValueId) → List ValueId
  | [] => []
  | .index v :: xs => v :: values xs
  | .field _ :: xs | .payload .. :: xs | .deref :: xs | .unionField _ :: xs => values xs

theorem numbered {xs : List (Step Nat)} {vs : List ValueId}
    (h : Program.collect m xs = some vs) :
    ∃ ys, number m xs = some ys ∧ ys.map Step.eraseIndex = xs.map Step.eraseIndex ∧
      values ys = vs := by
  induction xs generalizing vs with
  | nil => simp_all [number, Program.collect, values]
  | cons x xs ih =>
    cases x with
    | index i =>
      simp only [Program.collect, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨v, hv, rest, hr, rfl⟩ := h
      obtain ⟨ys, hn, he, hs⟩ := ih hr
      exact ⟨.index v :: ys, by simp [number, hv, hn], by simp [Step.eraseIndex, he],
        by simp [values, hs]⟩
    | field | payload | deref | unionField =>
      obtain ⟨ys, hn, he, hs⟩ := ih h
      simp [number, hn, Step.eraseIndex, he, values, hs]

/-- Erasure and the packed vector jointly determine all element positions. -/
theorem packed {xs ys : List (Step ValueId)} :
    xs = ys ↔ xs.map Step.eraseIndex = ys.map Step.eraseIndex ∧ values xs = values ys := by
  refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, ?_⟩
  induction xs generalizing ys with
  | nil => simp; exact fun h _ => h
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      specialize ih (ys := ys)
      cases x <;> cases y <;> simp [Step.eraseIndex, Step.element, values] <;> grind

/-- A successful source lookup names the same path as the CFG binding. -/
theorem lookup_numbered (ok : e.Checked) (read : e.bindings[p]? = some a)
    (found : Program.lookup e.bindings e.mapping m p = some s) :
    ∃ c xs, e.cells[s.path.index]? = some c ∧ c.addr = address a.place ∧
      number m a.place.steps = some xs ∧ xs.map Step.eraseIndex = a.place.steps.map Step.eraseIndex ∧
      values xs = s.indices := by
  obtain ⟨i, c, hm, hc, ha⟩ := ok.binding (List.mem_of_getElem? read)
  simp only [Program.lookup, read, hm, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
  obtain ⟨vs, hv, rfl⟩ := found
  obtain ⟨xs, hn, he, hs⟩ := numbered hv
  exact ⟨c, xs, hc, ha, hn, he, hs⟩

/-- The comparison is exact even for distinct CFG places and temporary
registers. Both tables are from the same ownership analysis. -/
theorem slot_identity (ok : e.Checked) (ra : e.bindings[p]? = some a)
    (rb : e.bindings[q]? = some b)
    (left : Program.lookup e.bindings e.mapping m p = some s)
    (right : Program.lookup e.bindings e.mapping m q = some t) :
    s = t ↔ a.place.root = b.place.root ∧ number m a.place.steps = number m b.place.steps := by
  obtain ⟨x, xs, hx, ax, nx, ex, vx⟩ := lookup_numbered ok ra left
  obtain ⟨y, ys, hy, ay, ny, ey, vy⟩ := lookup_numbered ok rb right
  have ids := cell_identity ok hx hy
  have fields : s = t ↔ s.path = t.path ∧ s.indices = t.indices := by
    cases s; cases t; exact Slot.mk.injEq .. |>.to_iff
  rw [fields, ids, ax, ay, nx, ny, Option.some.injEq, packed, ex, ey, vx, vy]
  simp [address, and_assoc]

end Blood.Compiler.Own.Vacancies
