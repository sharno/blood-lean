import Tests.Own.Fixtures
import Tests.Own.Queries

namespace Blood.Compiler.Own.Tests
open Fixtures

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

theorem counts : tables.length = 129 ∧
    (tables.map fun e => e.cells.length).sum = 706 ∧
    (tables.map fun e => e.cfg.length).sum = 358 ∧
    (tables.map fun e => e.bindings.length).sum = 359 ∧
    (tables.map fun e => e.cells.length ^ 2).sum = 5728 := by decide +kernel

theorem tables_ok : tables.all Export.check = true := by decide +kernel

variable {e : Export}

theorem checked (mem : e ∈ tables) : e.Checked :=
  Export.sound (List.all_eq_true.mp tables_ok _ mem)

/-- The source checks apply to every pair of physical path ids in every
exported body. The table whose times match is the one used for queries. -/
theorem all_pairs (mem : e ∈ tables) :
    ∃ out, e.replay = some out ∧ out.map Row.stamp = e.times ∧
      ∀ {a b : Id} {x y : Cell}, e.cells[a.index]? = some x → e.cells[b.index]? = some y →
        compare out a b = some (decide (x.addr.Covers y.addr), x.addr.alias y.addr) := by
  obtain ⟨⟨f, roots, ok⟩, ⟨out, run, times⟩, _, _⟩ := checked mem
  refine ⟨out, run, times, ?_⟩
  unfold Export.replay at run
  rw [← roots] at run
  intro a b x y left right
  exact reads ok run left right

open Overlap in
/-- The compiler's own CFG-to-path map mediates the agreement. No client
has to supply the path ids or an additional root equality assumption. -/
theorem all_places (mem : e ∈ tables) {x y : Binding} (p : x ∈ e.bindings)
    (q : y ∈ e.bindings) :
    (do
      let out ← e.replay
      let a ← e.mapping[x.path]?
      let b ← e.mapping[y.path]?
      return (← compare out a b).2) =
        Overlap.Tests.related .cfg (Overlap.Source.location x.place)
          (Overlap.Source.location y.place) := by
  have cert := checked mem
  obtain ⟨a, l, al, hit, left⟩ := cert.binding p
  obtain ⟨b, r, br, seen, right⟩ := cert.binding q
  obtain ⟨out, replayed, _, pairs⟩ := all_pairs mem
  simp only [replayed, Option.bind_eq_bind, Option.bind_some, al, br,
    pairs (a := a) (b := b) hit seen, left, right, Overlap.Tests.cfg_decision]
  rfl

/-- No timestamp is taken on faith. -/
example : ({ pick with times := pick.times.reverse } : Export).check = false := by decide +kernel

/-- A cycle or a missing top root cannot supply a valid certificate. -/
example : ({ pick with roots := [⟨0⟩] } : Export).check = false := by decide +kernel
example : Export.reconstruct [⟨⟨.local 0, []⟩, [⟨0⟩]⟩] 1 [⟨0⟩] = none := by decide +kernel

/-- All mapping rows matter, including aliases. -/
example : ({ pick with mapping := pick.mapping.reverse } : Export).check = false := by
  decide +kernel

end Blood.Compiler.Own.Tests
