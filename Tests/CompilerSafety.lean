import Blood.Compiler.Resources
import Tests.Fixtures

namespace Blood.Compiler.Tests
open Fixtures

private def acceptsBody (b : Body) : Bool := (verify b 120).isSome

-- The kernel reduces the checker on every fixture, including the loop.
example : bodies.all acceptsBody = true := by decide
example : (verify countdown 1).isSome = false := by decide

private def loopProof : Verified countdown := (verify countdown 120).get (by decide)
private def selectProof : Verified selectToken := (verify selectToken 120).get (by decide)

-- There is no bound on how often the graph reaches the loop header.
example {labels : Place → Nat} {i : Nat} {s : Store Nat}
    (ran : Arrives countdown runBlock (countdown.start labels) i s) :
    ∃ blk next, countdown.blocks[i]? = some blk ∧ runBlock blk s = some next :=
  loopProof.progress ran

-- On either branch the actual return has a surviving, reported lender.
example {labels : Place → Nat} {i t : Nat} {s out : Store Nat} {blk : Block}
    (ran : Arrives selectToken runBlock (selectToken.start labels) i s)
    (found : selectToken.blocks[i]? = some blk) (step : runBlock blk s = some out)
    (returned : blk.term = .ret t) :
    ∃ l, Store.fetch (temp t) out = some (.loan l) ∧ Survives selectToken out l ∧
      Reports selectToken l :=
  selectProof.view ran found step returned (elem := 3) (by decide)

-- Values occupy different slots after a real linear swap.
private def a : Place := ⟨.local 0, [.field 0]⟩
private def b : Place := ⟨.local 0, [.field 1]⟩
private def swapped : Option (Store Place) := do
  let blk ← Fixtures.flip.blocks[Fixtures.flip.entry]?
  runBlock blk (Fixtures.flip.start id)

example : (swapped.bind (Store.fetch a)) = some (.owner b) := by decide
example : (swapped.bind (Store.fetch b)) = some (.owner a) := by decide

private def flipProof : Verified Fixtures.flip := (verify Fixtures.flip 120).get (by decide)

example : Fixtures.flip.owners = [a, b] := by decide

-- Arbitrary successful returns, without a distinctness premise.
example {i t : Nat} {s out : Store Place} {blk : Block}
    (ran : Arrives Fixtures.flip runBlock (Fixtures.flip.start id) i s)
    (found : Fixtures.flip.blocks[i]? = some blk) (step : runBlock blk s = some out)
    (returned : blk.term = .ret t) (p : Place) :
    (deliveredIds Fixtures.flip t out).count p = if p ∈ [a, b] then 1 else 0 :=
  flipProof.once_per_place ran found step (.inl returned) p

-- A type-correct block can still return an uninitialized temporary.
private def noInit : Body := { reader with blocks := [⟨[], .ret 0⟩] }
example : noInit.typed = true := by decide
example : acceptsBody noInit = false := by decide

-- Filling the hole before returning cannot revive the old loan.
private def revoked : Body := { getToken with
  binders := [.mut]
  changes := [[⟨0, [.field 1]⟩]]
  temps := [3, 2]
  blocks := [⟨[.intrinsic 0 .lend [.site ⟨b, .view, .read⟩],
               .read 1 ⟨b, .move, .take⟩, .fill b 1], .ret 0⟩] }

example : revoked.typed = true := by decide
example : acceptsBody revoked = false := by decide

-- Missing loans and incorrect substitution rules cannot justify a return.
example : acceptsBody { getToken with origins := [[]] } = false := by decide
example : acceptsBody { getToken with origins := getPlain.origins } = true := by decide
example : acceptsBody { selectToken with origins := getPlain.origins } = false := by decide
example : acceptsBody { getToken with origins := [[⟨[], .view, [.held 0 [.field 1]]⟩]] } =
    false := by decide
example : acceptsBody { Fixtures.identity with origins := [[⟨[], .view, [.storage 0 []]⟩]] } =
    false := by decide

-- Deleting the second fill leaves the caller incomplete and a resource
-- in a temporary. The remaining instructions still have valid types.
private def missingFill : Body := { Fixtures.flip with
  blocks := Fixtures.flip.blocks.map fun block => { block with ops := block.ops.eraseIdx 6 } }
example : missingFill.typed = true := by decide
example : acceptsBody missingFill = false := by decide

end Blood.Compiler.Tests
