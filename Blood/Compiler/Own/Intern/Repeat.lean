import Blood.Compiler.Own.Intern.Export

namespace Blood.Compiler.Own
open Overlap (Key aliases)
namespace Intern

variable {t : Pool} {i : Id} {a : Address}

/-- Interpreting an additional step is associative with interning the
whole chain. The additional operation sees the updated index. -/
theorem Pool.project (t : Pool) (a : Address) (x : Key) :
    t.intern (a.project x) =
      (t.intern a).bind (fun result => result.pool.child result.id x) := by
  simp only [intern, Address.project, extend, List.foldlM_append, List.foldlM_cons,
    List.foldlM_nil, bind_pure]
  rfl

/-- All prefixes of a previously returned key are still cache hits,
so repeating its lookup does not touch the table, root order or map. -/
theorem Well.repeat (ok : Well t) (old : atId t.cells i = some (key a)) :
    t.intern a = some ⟨t, i⟩ := by
  obtain ⟨r, xs⟩ := a
  rw [← List.reverse_reverse xs] at old ⊢
  generalize xs.reverse = rev at old ⊢
  induction rev generalizing i with
  | nil =>
    have hit := (ok.index.exactIndex (.root (base r)) i).mpr ⟨_, rfl, old⟩
    simp [Pool.intern, Pool.root, Pool.extend, hit]
  | cons x rev ih =>
    rw [List.reverse_cons] at old ⊢
    let parent : Address := ⟨r, rev.reverse⟩
    change atId t.cells i = some ((key parent).child x) at old
    obtain ⟨up, known⟩ := ok.index.closed old
    have target : (Request.child up x).target t.cells = some ((key parent).child x) := by
      simp [Request.target, known]
    have hit := (ok.index.exactIndex _ _).mpr ⟨_, target, old⟩
    change t.intern (parent.project x) = _
    rw [Pool.project, ih known, Option.bind_some]
    simp [Pool.child, hit]

/-- A complete answer vector can be queried again in the same pool,
with no state changes, even in a different order with duplicates. -/
theorem Well.replay (ok : Well t) {xs : List Address} {answers : List Id}
    (stored : answers.map (atId t.cells) = xs.map (fun a => some (key a))) :
    Intern.seed t xs = some ⟨t, answers⟩ := by
  induction xs generalizing answers with
  | nil =>
    simp at stored
    subst answers
    rfl
  | cons a xs ih =>
    cases answers with
    | nil => contradiction
    | cons i is =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at stored
      rw [Intern.seed, ok.repeat stored.1]
      simp [ih stored.2]

/-- Link the checked graph's full mapping, including additional paths
materialized after the input CFG was seeded. -/
theorem after_materialization {e : Export} (consistent : e.Checked) (replayed : matchesExport e = true) :
    ∃ start final, seed Pool.empty e.initial = some start ∧
      seed start.pool (e.cells.map Cell.addr) = some final ∧
      start.answers <+: e.mapping ∧ final.pool.cells = e.cells ∧ final.pool.roots = e.roots ∧
      Well final.pool ∧ seed final.pool e.cfg = some ⟨final.pool, e.mapping⟩ := by
  obtain ⟨initial, final, run, more, _, partialMap, cells, roots, _, _, last⟩ :=
    realization replayed
  refine ⟨initial, final, run, more, partialMap, cells, roots, last.well, last.well.replay ?_⟩
  rw [cells]
  have rekey := congrArg (List.map (Option.map key)) (beq_iff_eq.mp consistent.same)
  simp [List.map_map, Function.comp_def] at rekey
  exact rekey

end Intern
end Blood.Compiler.Own
