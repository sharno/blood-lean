import Blood.Compiler.Own.Raw.Insert

namespace Blood.Compiler.Own.Raw
open Overlap (Key)
open Intern (Pool Found Base Request Index Well key base nextId)

namespace State

variable {s : State} {up : Id} {p : Path} {xs : List Id}

/-- Read an indexed pair of columns. -/
theorem columns {c : Cell} (get : s.pool.cells[up.index]? = some c) :
    ∃ p xs, s.paths[up.index]? = some p ∧ s.lists[up.index]? = some xs ∧ c = cell p xs := by
  simp only [pool, List.getElem?_zipWith] at get
  cases a : s.paths[up.index]? <;> cases b : s.lists[up.index]? <;>
    simp_all

/-- Updating the second column at a valid row is exactly one update
to the paired table. -/
theorem pair_update (a : s.paths[up.index]? = some p) (b : s.lists[up.index]? = some xs)
    (ys : List Id) :
    s.paths.zipWith cell (s.lists.set up.index ys) =
      s.pool.cells.set up.index (cell p ys) := by
  have within : up.index < s.pool.cells.length := by
    simp only [pool, List.length_zipWith]
    have := (List.getElem?_eq_some_iff.mp a).choose
    have := (List.getElem?_eq_some_iff.mp b).choose
    omega
  apply List.ext_getElem?
  intro i
  by_cases eq : up.index = i
  · subst i
    rw [List.getElem?_set_self within, List.getElem?_zipWith,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp b).choose, a]
  · rw [List.getElem?_set_ne eq, List.getElem?_zipWith, List.getElem?_set_ne eq]
    exact List.getElem?_zipWith.symm

/-- The visible state after a miss, when the parent was already present. -/
def appended (s : State) (up : Id) (p : Path) (xs : List Id) (x : Key) : State :=
  { s with
    paths := s.paths ++ [p.extend up x]
    lists := s.lists.set up.index (xs ++ [s.freshId]) ++ [[]]
    children := putEdge s.children ⟨up, x⟩ s.freshId }

theorem add_eq (prior : s.lists[up.index]? = some xs) (p : Path) (x : Key) :
    s.addChild up p x = some (s.appended up p xs x) := by
  have bound := (List.getElem?_eq_some_iff.mp prior).choose
  simp [addChild, appended, List.getElem?_append_left bound, prior, List.set_append_left _ _ bound]

theorem lookup_appended (s : State) (up : Id) (p : Path) (xs : List Id) (x : Key) :
    (s.appended up p xs x).lookup = Intern.insert s.lookup (.child up x) s.freshId := by
  funext q
  cases q <;> simp [lookup, appended, Intern.insert, putEdge]

/-- Every child list and map entry, not only the new key, agrees after
the write. -/
theorem pool_appended (room : s.Room) (align : s.Aligned) (a : s.paths[up.index]? = some p)
    (b : s.lists[up.index]? = some xs) (x : Key) :
    (s.appended up p xs x).pool =
      ⟨Intern.attach s.pool.cells up (cell p xs) x, s.pool.roots,
        Intern.insert s.pool.lookup (.child up x) (nextId s.pool.cells)⟩ := by
  have len : s.paths.length = (s.lists.set up.index (xs ++ [s.freshId])).length := by
    simpa [Aligned] using align
  rw [pool, lookup_appended]
  simp only [appended, List.zipWith_append len, pair_update a b]
  rw [room.id_eq align]
  rfl

theorem appended_meta (align : s.Aligned) (good : s.Accurate)
    (a : s.paths[up.index]? = some p) (xs : List Id) (x : Key) :
    (s.appended up p xs x).Aligned ∧ (s.appended up p xs x).Accurate := by
  refine ⟨by simpa [Aligned, appended] using align, ?_⟩
  intro row mem
  simp [appended] at mem
  rcases mem with old | rfl
  · exact good _ old
  · exact Path.extend_accurate (good p (List.mem_iff_getElem?.mpr ⟨_, a⟩)) _ _

/-- The concrete code succeeds whenever the abstract child call does,
using physical ordinals that fit in non-sentinel words. -/
theorem child_refines {x : Key} {answer : Found} (room : s.Room) (align : s.Aligned)
    (good : s.Accurate) (ok : s.pool.child up x = some answer) :
    ∃ actual, s.child up x = some actual ∧ actual.found = answer ∧ actual.state.Aligned ∧
      actual.state.Accurate ∧ actual.state.mapping = s.mapping := by
  have keyEq : s.pool.lookup (.child up x) = s.children ⟨up, x⟩ := rfl
  cases hit : s.children ⟨up, x⟩ with
  | some i =>
    simp only [Pool.child, keyEq, hit, pure] at ok
    cases ok
    exact ⟨⟨s, i⟩, by simp [child, hit], rfl, align, good, rfl⟩
  | none =>
    simp only [Pool.child, keyEq, hit, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨c, get, eq⟩ := ok
    obtain ⟨q, prior, read, list, rfl⟩ := columns get
    cases eq
    have fields := appended_meta align good read prior x
    refine ⟨⟨s.appended up q prior x, s.freshId⟩, ?_, ?_, fields.1, fields.2, rfl⟩
    · simp [child, hit, read, add_eq list]
    · simp only [Answer.found, pool_appended room align read list, room.id_eq align]

end State
end Blood.Compiler.Own.Raw
