import Blood.Compiler.Own.Raw.Child

namespace Blood.Compiler.Own.Raw
open Overlap (Key)
open Intern (Pool Found Base Request Index Well key base nextId)

namespace State

/-- The mutable loop shared by own_path_extend and own_path_intern. -/
def extend (s : State) (i : Id) (xs : List Key) : Option Answer :=
  xs.foldlM (fun a step => a.state.child a.id step) (⟨s, i⟩ : Answer)

/-- One root lookup followed by a path extension. -/
def intern (s : State) (a : Address) : Option Answer :=
  let r := s.root a.root
  r.state.extend r.id a.steps

/-- Seeding also appends each actual answer to cfg_to_own. -/
def seed (s : State) : List Address → Option State
  | [] => some s
  | a :: rest => do
    let result ← s.intern a
    let next := { result.state with mapping := result.state.mapping ++ [result.id] }
    next.seed rest

/-- Projection of each successful answer. -/
structure Corresponds (s : State) (actual : Answer) (logical : Found) : Prop where
  /-- Same updated pool and returned id. -/
  equal : actual.found = logical
  /-- Both vectors stay aligned for any future access. -/
  aligned : actual.state.Aligned
  /-- Both path flags stay exact. -/
  accurate : actual.state.Accurate
  /-- The extension and intern loops never write cfg_to_own. -/
  preserved : actual.state.mapping = s.mapping

variable {s : State} {i : Id} {out : Found} {xs : List Key} {a : Address}

theorem extend_refines (align : s.Aligned) (good : s.Accurate)
    (room : s.pool.cells.length + xs.length < 2^32 - 1)
    (run : s.pool.extend i xs = some out) :
    ∃ actual, s.extend i xs = some actual ∧ Corresponds s actual out := by
  induction xs generalizing s i with
  | nil =>
    cases run
    exact ⟨⟨s, i⟩, rfl, rfl, align, good, rfl⟩
  | cons step xs ih =>
    rw [Pool.extend, List.foldlM_cons] at run
    obtain ⟨next, hit, tail⟩ := Option.bind_eq_some_iff.mp run
    rw [List.length_cons] at room
    have enough : s.Room := by rw [Room, ← pool_length align]; omega
    obtain ⟨actual, read, rfl, aligned, accurate, mapping⟩ :=
      child_refines (up := i) enough align good hit
    have bound : actual.state.pool.cells.length ≤ s.pool.cells.length + 1 :=
      Intern.child_cost (t := s.pool) hit
    obtain ⟨final, done, ok⟩ := ih (s := actual.state) (i := actual.id)
      aligned accurate (by omega) tail
    refine ⟨final, ?_, ok.equal, ok.aligned, ok.accurate, ok.preserved.trans mapping⟩
    rw [extend, List.foldlM_cons, read]
    exact done

theorem intern_refines (align : s.Aligned) (good : s.Accurate)
    (room : s.pool.cells.length + (1 + a.steps.length) < 2^32 - 1)
    (run : s.pool.intern a = some out) :
    ∃ actual, s.intern a = some actual ∧ Corresponds s actual out := by
  have space : s.Room := by rw [Room, ← pool_length align]; omega
  have same := root_refines space align a.root
  obtain ⟨aligned, accurate, keep⟩ := root_meta align good a.root
  have bound := Intern.root_cost s.pool a.root
  rw [← same] at bound
  unfold Pool.intern at run
  rw [← same] at run
  simp only [Answer.found] at run bound
  obtain ⟨actual, hit, full⟩ := extend_refines (s := (s.root a.root).state)
    (i := (s.root a.root).id) (xs := a.steps) aligned accurate (by omega) run
  exact ⟨actual, hit, full.equal, full.aligned, full.accurate, full.preserved.trans keep⟩

/-- Full sequence of physical inputs starting at any aligned table,
with enough free ordinals for the conservative cost. -/
theorem seed_refines {requests : List Address} {batch : Intern.Batch}
    (align : s.Aligned) (good : s.Accurate)
    (room : s.pool.cells.length + Intern.cost requests < 2^32 - 1)
    (run : Intern.seed s.pool requests = some batch) :
    ∃ actual, s.seed requests = some actual ∧ actual.pool = batch.pool ∧
      actual.Aligned ∧ actual.Accurate ∧ actual.mapping = s.mapping ++ batch.answers := by
  induction requests generalizing s batch with
  | nil =>
    cases run
    exact ⟨s, rfl, rfl, align, good, (List.append_nil _).symm⟩
  | cons a requests ih =>
    rw [Intern.seed] at run
    obtain ⟨result, head, part⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨tail, rest, eq⟩ := Option.bind_eq_some_iff.mp part
    cases eq
    have upper : Intern.cost (a :: requests) = 1 + a.steps.length + Intern.cost requests :=
      by simp [Intern.cost]
    rw [upper] at room
    have len := Intern.intern_cost head
    obtain ⟨first, taken, rfl, aligned, accurate, keep⟩ :=
      intern_refines (a := a) align good (by omega) head
    let next := { first.state with mapping := first.state.mapping ++ [first.id] }
    have size : next.pool.cells.length ≤ s.pool.cells.length + (1 + a.steps.length) := len
    obtain ⟨actual, done, equal, state, fields, map⟩ :=
      ih (s := next) (batch := tail) aligned accurate (by omega) rest
    refine ⟨actual, ?_, equal, state, fields, ?_⟩
    · rw [seed, taken]
      exact done
    · simp [map, next, keep, Answer.found]

end State

/-- All actual requests succeed with stable, accurately classified
metadata under the same capacity condition as the clock theorem. -/
theorem constructs {xs : List Address} (room : 1 + 2 * Intern.cost xs < 2^32) :
    ∃ s : State, State.empty.seed xs = some s ∧ s.Aligned ∧ s.Accurate ∧
      Intern.Complete Pool.empty xs ⟨s.pool, s.mapping⟩ ∧ 1 + 2 * s.pool.cells.length < 2^32 := by
  obtain ⟨batch, run, verified⟩ := Intern.Well.empty.seed xs
  have bound := Intern.capacity room run
  rw [← State.empty_pool] at run
  have upper : State.empty.pool.cells.length + Intern.cost xs < 2^32 - 1 := by
    rw [State.empty_pool]
    simp [Pool.empty]
    omega
  obtain ⟨actual, done, eq, aligned, fields, mapping⟩ :=
    State.seed_refines (s := State.empty) rfl (by simp [State.Accurate, State.empty]) upper run
  simp only [State.empty, List.nil_append] at mapping
  refine ⟨actual, done, aligned, fields, ?_, ?_⟩ <;> rw [eq]
  · rw [mapping]
    exact verified
  · exact bound

end Blood.Compiler.Own.Raw
