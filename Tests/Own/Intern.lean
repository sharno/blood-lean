import Tests.Own.Traversal
import Blood.Compiler.Own.Intern.Capacity

namespace Blood.Compiler.Own.Tests
open Intern

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Intern the incoming requests, number their forest with the parsed
procedure, and ask both source queries by positions in the input list. -/
def ask (xs : List Address) (m n : Nat) : Option (Bool × Bool) := do
  let batch ← seed Pool.empty xs
  let i ← batch.answers[m]?
  let j ← batch.answers[n]?
  guard (1 + 2 * batch.pool.cells.length < 2^32)
  runQueries ⟨batch.pool.cells, batch.pool.roots, Export.blank⟩ i j

variable {xs : List Address} {m n : Nat} {a b : Address}

/-- The canonical answers for arbitrary well-sized inputs, including
repeated addresses, mixed projections and multiple arena blocks. -/
theorem intern_queries (room : 1 + 2 * cost xs < 2^32) (l : xs[m]? = some a)
    (r : xs[n]? = some b) :
    ask xs m n = some (decide ((key a).Covers (key b)), (key a).alias (key b)) := by
  obtain ⟨out, seeded, done⟩ := Well.empty.seed xs
  obtain ⟨i, left, ha⟩ := done.answer l
  obtain ⟨j, right, hb⟩ := done.answer r
  obtain ⟨lc, hl, le⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨rc, hr, re⟩ := Option.map_eq_some_iff.mp hb
  have storedL : stores out.pool i lc.addr := by simp [stores, hl]
  have storedR : stores out.pool j rc.addr := by simp [stores, hr]
  have prefixEq := done.well.covers storedL storedR
  have aliasEq := done.well.alias storedL storedR
  rw [le, re] at prefixEq aliasEq
  have fits := capacity room seeded
  obtain ⟨f, roots, valid⟩ := done.well.layout.valid fits
  unfold ask
  simp only [seeded, left, right, Option.bind_eq_bind, Option.bind_some, guard, fits, ite_true]
  change runQueries _ i j = _
  rw [← roots, source_queries valid Export.blank hl hr, aliasEq]
  by_cases h : (key a).Covers (key b)
  · simp [h, prefixEq.mpr h]
  · simp [h, mt prefixEq.mp h]

/-- Every true CFG decision remains true after interning, including
cases where the arena slot merges two keys. -/
theorem no_lost_alias (room : 1 + 2 * cost xs < 2^32) (l : xs[m]? = some a)
    (r : xs[n]? = some b) (yes : a.alias b = true) :
    (ask xs m n).map Prod.snd = some true := by
  rw [intern_queries room l r, preserves_alias yes]
  rfl

/-- Full agreement when the two roots are distinct cache objects or
identical, as for any pair of locals or compiler temporaries. -/
theorem ordinary_queries (room : 1 + 2 * cost xs < 2^32) (l : xs[m]? = some a)
    (r : xs[n]? = some b) (separate : base a.root = base b.root → a.root = b.root) :
    ask xs m n = some (decide (a.Covers b), a.alias b) := by
  rw [intern_queries room l r, (agrees separate).2]
  by_cases h : a.Covers b
  · simp [h, (agrees separate).1.mpr h]
  · simp [h, mt (agrees separate).1.mp h]

/-- The optimized graph routine and interning followed by the three
checked declarations agree on any corresponding pair with distinct or
identical storage roots. No physical path ids are supplied. -/
theorem cfg_seeded {p q : Place} (room : 1 + 2 * cost xs < 2^32)
    (l : xs[m]? = some (address p)) (r : xs[n]? = some (address q))
    (sep : base p.root = base q.root → p.root = q.root) :
    (ask xs m n).map Prod.snd =
      Overlap.Tests.related .cfg (Overlap.Source.location p) (Overlap.Source.location q) := by
  rw [ordinary_queries room l r sep, Overlap.Tests.cfg_decision]
  rfl

/-- Even under arena coalescing, a negative answer is sufficient for
separation after evaluating arbitrary index registers on both sides. -/
theorem apart_after_indices {p q : Place} (room : 1 + 2 * cost xs < 2^32)
    (l : xs[m]? = some (address p)) (r : xs[n]? = some (address q))
    (noneOverlap : (ask xs m n).map Prod.snd = some false)
    (root : p.root = q.root) (left right : Indices) :
    let a := p.steps.map (Step.evaluate left)
    let c := q.steps.map (Step.evaluate right)
    ¬ a <+: c ∧ ¬ c <+: a := by
  apply Overlap.evaluated _ root left right
  apply Bool.eq_false_iff.mpr
  intro combined
  rw [no_lost_alias room l r combined] at noneOverlap
  contradiction

theorem input_counts : (Fixtures.tables.map fun e => e.initial.length).sum = 347 ∧
    (Fixtures.tables.filter fun e => e.initial.length < e.cfg.length).length = 8 := by
  decide +kernel

theorem reproduced : Fixtures.tables.all matchesExport = true := by decide +kernel

/-- Initial CFG paths can be extended after checking, as happens when
an owning leaf needs a new place. The original answers persist. -/
theorem before_after {e : Export} (mem : e ∈ Fixtures.tables) :
    ∃ start final, seed Pool.empty e.initial = some start ∧
      seed start.pool (e.cells.map Cell.addr) = some final ∧
      start.answers <+: e.mapping ∧ final.pool.cells = e.cells ∧ final.pool.roots = e.roots ∧
      Well final.pool ∧ seed final.pool e.cfg = some ⟨final.pool, e.mapping⟩ :=
  after_materialization (checked mem) (List.all_eq_true.mp reproduced _ mem)

-- Invalid answers and wrong phase order must fail validation.
example : matchesExport { Fixtures.shareOneLiteral1 with initial := Fixtures.shareOneLiteral1.cfg } =
    false := by decide +kernel
example : matchesExport { Fixtures.pick with roots := Fixtures.pick.roots.reverse } = false := by
  decide +kernel

-- Distinct arena block inputs use the same root slot. Union projections
-- on a local can alias without either being a prefix.
example : (seed Pool.empty [⟨.arena 4, []⟩, ⟨.arena 8, []⟩]).map Batch.answers =
    some [⟨0⟩, ⟨0⟩] := by decide +kernel

example : (seed Pool.empty [⟨.temp 1, []⟩, ⟨.local 1, []⟩]).map Batch.answers =
    some [⟨0⟩, ⟨1⟩] := by decide +kernel

example :
    ask [⟨.local 0, [.unionField 0]⟩, ⟨.local 0, [.unionField 1]⟩] 0 1 =
      some (false, true) := by
  rw [intern_queries (a := ⟨.local 0, [.unionField 0]⟩) (b := ⟨.local 0, [.unionField 1]⟩)
    (by decide) rfl rfl]
  decide

end Blood.Compiler.Own.Tests
