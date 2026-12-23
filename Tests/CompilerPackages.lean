import Blood.Compiler.Safety
import Tests.Fixtures

namespace Blood.Compiler.Tests.Packages
open Fixtures

private def result (b : Body) : Option (Cell Place) := do
  let block ← b.blocks[b.entry]?
  let .ret t := block.term | none
  let out ← runBlock block (b.start id)
  Store.fetch (temp t) out

-- The output order is intentionally different from the order of the parameters.
example : result twoViews =
    some (.package (.record 3 [2, 2]) [.held (slot 1), .held (slot 0)]) := by decide
example : result aliasViews =
    some (.package (.record 3 [2, 2]) [.held (slot 0), .held (slot 0)]) := by decide
example : result heldToken = some (.loan (.held ⟨.local 0, [.field 0]⟩)) := by decide
example : result wrapToken = some (.package (.record 2 [3]) [.storage (slot 0)]) := by decide
example : result packed = some (.package .array
    [.storage ⟨.local 0, [.field 0]⟩, .storage ⟨.local 0, [.field 1]⟩]) := by decide

-- A constructor with a missing field must fail even when all remaining
-- sources occur in the summary.
private def truncated : Body := { twoViews with blocks := twoViews.blocks.map fun block =>
  { block with ops := block.ops.map fun op => match op with
    | .make dst shape parts => .make dst shape (parts.take 1)
    | other => other } }

example : truncated.typed = false := by decide
example : (verify truncated 30).isSome = false := by decide
example : twoViews.packOK (.record 3 [2, 1]) 2 [0, 1] = false := by decide
example : packed.packOK .array 10 [4] = false := by decide

-- Both source ordinals still appear, but each is assigned to the wrong field.
private def switched : Body := { twoViews with origins := [[
  ⟨[.field 0], .view, [.held 0 []]⟩, ⟨[.field 1], .view, [.held 1 []]⟩]] }
example : switched.typed = true := by decide
example : (verify switched 30).isSome = false := by decide

private def missingIndex : Body := { packed with origins :=
  [[⟨[.element], .view, [.storage 0 [.field 0]]⟩]] }
example : (verify missingIndex 30).isSome = false := by decide

private def both : Verified twoViews := (verify twoViews 30).get (by decide)
example {labels : Place → Nat} {i t n : Nat} {s out : Store Nat} {block : Block}
    {shape : Shape} {sources : List Lender} {l : Lender}
    (ran : Arrives twoViews runBlock (twoViews.start labels) i s)
    (found : twoViews.blocks[i]? = some block) (step : runBlock block s = some out)
    (returned : block.term = .ret t)
    (made : Store.fetch (temp t) out = some (.package shape sources))
    (atIndex : sources[n]? = some l) :
    Survives twoViews out l ∧ ReportsAt twoViews (shape.output n) l :=
  both.component ran found step returned made atIndex

end Blood.Compiler.Tests.Packages
