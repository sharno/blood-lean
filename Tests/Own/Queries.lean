import Blood.Compiler.Own.Source.Read
import Tests.Overlap.Bridge

namespace Blood.Compiler.Own.Tests
open Blood.Surface.Tests
open Blood.Compiler.Own.Source

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- First 118 lines of compiler/own/types/paths.blood. -/
def source := include_str "../../bridge/upstream/own_paths.blood"

theorem covers_source : covers.reader (excerpt source 102 107) = some covers.erase := by
  decide +kernel

theorem overlaps_source : overlaps.reader (excerpt source 111 118) = some overlaps.erase := by
  decide +kernel

/-- The same partial, source-checked library is available to both queries. -/
def readQuery (fn : Query) (text : String) (rows : List Row) (a b : Id) : Option Bool :=
  fn.checked text (meaning Overlap.Tests.mayAlias) (rows, a, b, ())

/-- Run both routines on the same result of traversal. -/
def compare (rows : List Row) (a b : Id) : Option (Bool × Bool) := do
  let prefixAnswer ← readQuery covers (excerpt source 102 107) rows a b
  let aliasAnswer ← readQuery overlaps (excerpt source 111 118) rows a b
  return (prefixAnswer, aliasAnswer)

variable {d : Table} {f : Forest} {before : Id → Stamp} {rows : List Row}
  {a b : Id} {x y : Cell}

theorem reads (ok : Valid d f) (success : finish d f.roots before = some rows)
    (left : d[a.index]? = some x) (right : d[b.index]? = some y) :
    compare rows a b = some (decide (x.addr.Covers y.addr), x.addr.alias y.addr) := by
  obtain ⟨u, hu, eu, first⟩ := ok.lookup success left
  obtain ⟨v, hv, ev, second⟩ := ok.lookup success right
  rw [compare, readQuery, readQuery, Prove.Source.Typed.Function.checked_eq covers_source,
    Prove.Source.Typed.Function.checked_eq overlaps_source]
  rw [covers_run _ (a := a) (b := b) first second,
    overlaps_run Overlap.Tests.checked_alias (a := a) (b := b) first second]
  have contains := Forest.exact_intervals ok.shape hu hv
  have alias := Forest.overlap ok.shape hu hv
  rw [eu, ev] at contains alias
  simp only [Option.bind_eq_bind, Option.bind_some, alias]
  change some (decide (u.stamp.Contains v.stamp), x.addr.alias y.addr) = _
  simp [contains]

/-- Totality and the two exact decisions in one statement. -/
theorem final_queries (ok : Valid d f) (prior : Id → Stamp)
    (left : d[a.index]? = some x) (right : d[b.index]? = some y) :
    (finish d f.roots prior).bind (fun output => compare output a b) =
      some (decide (x.addr.Covers y.addr), x.addr.alias y.addr) := by
  rw [ok.completes, Option.bind_some]
  exact reads ok (ok.completes prior) left right

open Overlap in
/-- Connect back to the caller's actual CFG comparison, even when two
indices came from different temporaries. -/
theorem cfg_agrees (ok : Valid d f) (prior : Id → Stamp)
    (left : d[a.index]? = some x) (right : d[b.index]? = some y)
    {p q : Place} (xp : x.addr = address p) (yq : y.addr = address q) :
    ((finish d f.roots prior).bind (fun output => compare output a b)).map Prod.snd =
      Overlap.Tests.related .cfg (Overlap.Source.location p) (Overlap.Source.location q) := by
  rw [final_queries ok prior left right, Overlap.Tests.cfg_decision, xp, yq]
  rfl

/-- Distinct checked parameters with a positive ownership alias decision
can only be touched read-only. -/
theorem read_only (ok : Valid d f) (prior : Id → Stamp)
    (left : d[a.index]? = some x) (right : d[b.index]? = some y)
    {p q : Place} (xp : x.addr = address p) (yq : y.addr = address q)
    {g : Body} (verified : Verified g) (arg : p ∈ g.parameters) (other : q ∈ g.parameters)
    (ne : p ≠ q) (alias :
      ((finish d f.roots prior).bind (fun output => compare output a b)).map Prod.snd = some true) :
    p.root = q.root ∧ ∀ t ∈ g.touches, t.place.root = p.root → t.mode = .read := by
  rw [cfg_agrees ok prior left right xp yq] at alias
  exact Overlap.Tests.checked_read_only verified arg other ne alias

end Blood.Compiler.Own.Tests
