import Blood.Compiler.Region.Safety
import Tests.Fixtures

namespace Blood.Compiler.Region.Tests
open Fixtures

private def accepted (b : Body) : Bool := (verify b 100).isSome

example : regions.length = 4 := by decide
example : regions.all accepted = true := by decide

private def nested : Verified secondRegion := (verify secondRegion 100).get (by decide)

example {pc dst idx : Nat} {s mid : State Ticket} {blk : Block} {before after : List Op}
    {r : Root} {how : Use} (arrived : At secondRegion pc s)
    (found : secondRegion.blocks[pc]? = some blk)
    (access : blk.ops = before ++ .read dst ⟨⟨r, [.index idx]⟩, how, .copy⟩ :: after)
    (ran : run runtime before s = some mid) :
    ∃ i t, mid.slots.lookup r = some (.slice i t) ∧ mid.stack.lookup i = some t :=
  (nested.live_access arrived found access ran).2

private def select : Verified scratchSelect := (verify scratchSelect 100).get (by decide)

example {pc result : Nat} {s out : State Ticket} {blk : Block}
    (arrived : At scratchSelect pc s) (found : scratchSelect.blocks[pc]? = some blk)
    (returns : blk.term = .ret result) (ran : block runtime blk s = some out) :
    out.stack = [] ∧ out.read (.temp result) = some .bits :=
  ⟨(select.returned arrived found returns ran).1, (select.returned arrived found returns ran).2.1⟩

-- Reverse the two exits of the real nested graph, leaving the types unchanged.
private def crossed : Body := {secondRegion with blocks := secondRegion.blocks.map fun b =>
  {b with ops := b.ops.map fun op => match op with
    | .leave i => .leave (1 - i)
    | other => other}}

example : crossed.typed = true ∧ accepted crossed = false := by decide

private def replaceAccess (ops : List Op) : Body :=
  {scratchInline with blocks := scratchInline.blocks.map fun b =>
    {b with ops := b.ops.flatMap fun op => match op with
      | .read _ ⟨⟨_, [.index _]⟩, _, _⟩ => ops ++ [op]
      | other => [other]}}

-- Replacing the provider with a fresh incarnation must not revive temp 2.
private def stale := replaceAccess [.leave 0, .enter 0]
example : stale.typed = true ∧ accepted stale = false := by decide
example : accepted (replaceAccess [.enter 1, .leave 1]) = true := by decide

-- An open arena at return fails the exit check even with no subsequent reads.
private def leaked : Body := {scratch with blocks := scratch.blocks.map fun b =>
  {b with ops := b.ops.dropLast}}
example : leaked.typed = true ∧ accepted leaked = false := by decide

-- An unbounded number of visits with the old slice pointer retained in a
-- temporary. Each fresh allocation replaces it before the next access.
private def loop : Body := {scratchInline with blocks := scratchInline.blocks.map fun b =>
  {b with term := .jump 0}}

private def cyclic : Verified loop := (verify loop 100).get (by decide)
example {pc : Nat} {s : State Ticket} (arrived : At loop pc s) :
    ∃ blk out, loop.blocks[pc]? = some blk ∧ block runtime blk s = some out :=
  cyclic.progress arrived

end Blood.Compiler.Region.Tests
