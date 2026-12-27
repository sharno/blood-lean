import Blood.Compiler.Ownership.Replay
import Tests.Ownership.Examples

namespace Blood.Compiler.Ownership.Tests
open Blood.Compiler.Ownership.Fixtures

private def edit (d : ResourceProc) (change : Body → Body) : ResourceProc :=
  { d with decl := { d.decl with body := change d.decl.body } }

private def atBlock (d : ResourceProc) (pc : Nat) (change : Block → Block) : ResourceProc :=
  edit d fun b => { b with blocks := b.blocks.modify pc change }

private def withoutReads := edit report fun b => { b with reads := [[], []] }
private def withoutWrites := edit report fun b => { b with changes := [[], []] }
private def noOrigin := edit report fun b => { b with origins := [[]] }
private def wrongField := edit report fun b =>
  { b with origins := [[⟨[], .mut, [.storage 1 [.field 1]]⟩]] }
private def falseExclusive := edit relay fun b =>
  { b with origins := [[⟨[], .mut, [.held 1 []]⟩]] }
private def missingSecond := edit bundle fun b =>
  { b with origins := [[⟨[.field 0], .view, [.held 2 []]⟩]] }

/-- Remove the owner after taking the view and immediately put it back.
The old handle must stay unusable even though the right owner is present. -/
private def stale := atBlock swap 0 fun block =>
  let first : Place := ⟨.local 1, [.field 0]⟩
  { block with ops := block.ops ++ [.read 3 ⟨first, .move, .take⟩, .fill first 3] }

private def doubled := atBlock report 3 fun block =>
  { block with ops := block.ops ++ block.ops.drop 1 }

private def skipped := atBlock report 3 fun block => { block with ops := [] }
private def openMask := atBlock report 4 fun block => { block with ops := [] }
private def badMask := atBlock report 4 fun block =>
  { block with ops := [.intrinsic 15 .unwindEnd [.temp 5]] }

private def badRow := atBlock fallible 5 fun block => { block with term := .raise 0 6 }
private def dead := atBlock fallible 8 fun block => { block with term := .unreachable }

-- These still decode and pass all the static checks. It takes the
-- reachable states and exit obligations to distinguish them.
example :
    [noOrigin, wrongField, falseExclusive, missingSecond, stale, doubled, skipped, openMask].all
      (fun p => signature (.linked program p) && !accepts (p, one)) = true := by decide +kernel

-- The raw replay gets all the way through the refill in block zero,
-- but fails at the terminator whose operand has been revoked.
example :
    let x := Subject.linked program stale
    ((replay x 0 (beginState x) []).map fun (_, s) =>
      (s.store.lookup ⟨.local 1, [.field 0]⟩, s.store.lookup (temp 12))) =
      some (some (.owner ⟨.local 1, [.field 1]⟩), some .hole) ∧
    (replay x 0 (beginState x) [1, 3, 4, 2]).isSome = false := by decide +kernel

example :
    [withoutReads, withoutWrites, badMask, badRow, dead].all
      (fun p => !signature (.linked program p) && !accepts (p, one)) = true := by decide +kernel

example : (verify (.linked [] report) one 350).isSome = false ∧
    (verify (.linked [{finish with fields := []}] report) one 350).isSome = false := by
  decide +kernel

example : accepts (choose, .scheduled {deferred := [.always 1, .always 0]}) = false ∧
    accepts (direct, one) = false ∧ accepts (report, immediate) = false ∧
    accepts (deliver, .scheduled {deferred := [.always 0, .onError 1], returned := some 0}) = false ∧
    accepts (deliver, pair) = false ∧ accepts (report, .transfer) = false := by decide +kernel

end Blood.Compiler.Ownership.Tests
