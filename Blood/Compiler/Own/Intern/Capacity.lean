import Blood.Compiler.Own.Intern.Repeat

namespace Blood.Compiler.Own
open Overlap (Key aliases)
namespace Intern

/-- A conservative capacity estimate before deduplicating any keys.
One root plus one path per projection of each request suffices. -/
def cost (xs : List Address) := (xs.map (fun a => 1 + a.steps.length)).sum

variable {t : Pool} {i : Id} {found : Found}

theorem root_cost (t : Pool) (r : Root) :
    (t.root r).pool.cells.length ≤ t.cells.length + 1 := by
  unfold Pool.root
  dsimp only
  split <;> simp

theorem child_cost {x : Key} (hit : t.child i x = some found) :
    found.pool.cells.length ≤ t.cells.length + 1 := by
  unfold Pool.child at hit
  dsimp only at hit
  split at hit
  · cases hit
    simp
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
    obtain ⟨c, _, eq⟩ := hit
    cases eq
    simp [attach_length]

theorem extend_cost {xs : List Key} (hit : t.extend i xs = some found) :
    found.pool.cells.length ≤ t.cells.length + xs.length := by
  induction xs generalizing t i with
  | nil =>
    cases hit
    exact Nat.le_refl _
  | cons x xs ih =>
    rw [Pool.extend, List.foldlM_cons] at hit
    obtain ⟨next, step, tail⟩ := Option.bind_eq_some_iff.mp hit
    have one := child_cost (t := t) step
    have more := ih (t := next.pool) (i := next.id) tail
    rw [List.length_cons]
    omega

theorem intern_cost {a : Address} (hit : t.intern a = some found) :
    found.pool.cells.length ≤ t.cells.length + (1 + a.steps.length) := by
  have remaining := extend_cost (t := (t.root a.root).pool) (i := (t.root a.root).id)
    (xs := a.steps) hit
  have := root_cost t a.root
  omega

theorem seed_cost {xs : List Address} {out : Batch} (run : seed t xs = some out) :
    out.pool.cells.length ≤ t.cells.length + cost xs := by
  induction xs generalizing t out with
  | nil =>
    cases run
    exact Nat.le_refl _
  | cons a xs ih =>
    rw [seed] at run
    obtain ⟨found, hit, tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rest, later, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    have length := intern_cost hit
    have bound := ih later
    have unfoldCost : cost (a :: xs) = 1 + a.steps.length + cost xs := by simp [cost]
    rw [unfoldCost]
    change rest.pool.cells.length ≤ _
    omega

/-- Width condition sufficient for all root ordinals, edge ids and the
two clock writes per physical row. -/
theorem capacity {xs : List Address} {out : Batch}
    (input : 1 + 2 * cost xs < 2^32) (run : seed Pool.empty xs = some out) :
    1 + 2 * out.pool.cells.length < 2^32 := by
  have bound := seed_cost run
  simp [Pool.empty] at bound
  omega

end Intern
end Blood.Compiler.Own
