import Blood.Compiler.Own.Intern.Correct

namespace Blood.Compiler.Own
open Overlap (Key aliases)
namespace Intern

/-- Follow a suffix of arbitrary length, including zero. -/
def PathKey.extend (p : PathKey) (xs : List Key) : PathKey := ⟨p.object, p.steps ++ xs⟩

variable {t : Pool} {i : Id} {p : PathKey}

theorem Well.extend (ok : Well t) (parent : atId t.cells i = some p) (xs : List Key) :
    ∃ result, t.extend i xs = some result ∧ Correct t result (p.extend xs) := by
  induction xs generalizing t i p with
  | nil =>
    simp only [PathKey.extend, List.append_nil]
    exact ⟨⟨t, i⟩, rfl, ok, parent, .refl _⟩
  | cons x xs ih =>
    obtain ⟨next, step, first⟩ := ok.child parent x
    obtain ⟨final, run, rest⟩ := ih first.well first.found
    have keyEq : (p.child x).extend xs = p.extend (x :: xs) := by
      simp [PathKey.extend, PathKey.child]
    rw [keyEq] at rest
    refine ⟨final, ?_, rest.well, rest.found, first.stable.trans rest.stable⟩
    rw [Pool.extend, List.foldlM_cons, step]
    exact run

theorem Well.intern (ok : Well t) (a : Address) :
    ∃ result, t.intern a = some result ∧ Correct t result (key a) := by
  have r := ok.root a.root
  obtain ⟨out, run, proper⟩ := r.well.extend r.found a.steps
  exact ⟨out, run, proper.well, proper.found, r.stable.trans proper.stable⟩

/-- The final pool and the CFG-to-ownership mapping in request order. -/
structure Batch where
  /-- All prefixes encountered. -/
  pool : Pool
  /-- One answer for every input, with duplicates retained. -/
  answers : List Id

/-- Sequential calls corresponding to the first phase of domain seeding. -/
def seed (t : Pool) : List Address → Option Batch
  | [] => some ⟨t, []⟩
  | a :: xs => do
    let found ← t.intern a
    let tail ← seed found.pool xs
    return ⟨tail.pool, found.id :: tail.answers⟩

/-- Keys are read in the final state, even at the earliest answers. -/
structure Complete (before : Pool) (requests : List Address) (out : Batch) : Prop where
  /-- The final pool can still be extended. -/
  well : Well out.pool
  /-- Initial entries survive. -/
  stable : Keeps before out.pool
  /-- Exact key equality, with neither omissions nor inserted answers. -/
  responses : out.answers.map (atId out.pool.cells) = requests.map (fun a => some (key a))

theorem Well.seed (ok : Well t) (xs : List Address) :
    ∃ result, seed t xs = some result ∧ Complete t xs result := by
  induction xs generalizing t with
  | nil => exact ⟨⟨t, []⟩, rfl, ok, .refl _, rfl⟩
  | cons a xs ih =>
    obtain ⟨found, read, first⟩ := ok.intern a
    obtain ⟨tail, run, rest⟩ := ih first.well
    refine ⟨⟨tail.pool, found.id :: tail.answers⟩, ?_, rest.well,
      first.stable.trans rest.stable, ?_⟩
    · simp [seed, read, run]
    · simp only [List.map_cons, rest.responses, rest.stable.retain first.found]

namespace Complete

variable {xs : List Address} {out : Batch}

theorem length (ok : Complete t xs out) : out.answers.length = xs.length := by
  simpa using congrArg List.length ok.responses

theorem answer (ok : Complete t xs out) {n : Nat} {a : Address} (req : xs[n]? = some a) :
    ∃ id, out.answers[n]? = some id ∧ atId out.pool.cells id = some (key a) := by
  have eq := congrArg (fun l => l[n]?) ok.responses
  simp only [List.getElem?_map, req, Option.map_some, Option.map_eq_some_iff] at eq
  exact eq

/-- Two requests have the same id iff they have the same complete
canonical key, including their exact sequence of projections. -/
theorem same_id (ok : Complete t xs out) {m n : Nat} {a b : Address}
    (l : xs[m]? = some a) (r : xs[n]? = some b) :
    out.answers[m]? = out.answers[n]? ↔ key a = key b := by
  obtain ⟨left, hl, kl⟩ := ok.answer l
  obtain ⟨right, hr, kr⟩ := ok.answer r
  rw [hl, hr, Option.some.injEq]
  constructor
  · rintro rfl
    exact Option.some.inj (kl.symm.trans kr)
  · intro eq
    rw [eq] at kl
    exact ok.well.index.unique kl kr

end Complete
end Intern
end Blood.Compiler.Own
