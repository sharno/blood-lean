import Blood.Compiler.Cleanup.Safety
import Tests.Fixtures

namespace Blood.Compiler.Cleanup.Tests
open Fixtures

private def one : Schedule := {deferred := [.always 0]}
private def pair : Schedule := {deferred := [.always 0, .always 1]}
private def onFailure : Schedule := {deferred := [.onError 0], returned := some 0}
/-- The first input is always cleaned up. The second transfers on success. -/
def transaction : Schedule := {deferred := [.always 0, .onError 1], returned := some 1}
private def direct : Schedule := {direct := [slot 0]}

private def accepted (proc : ResourceProc) (schedule : Schedule) : Bool :=
  (verify cleanups proc schedule 350).isSome

example : cleanups.length = 8 ∧ consumer finish = true := by decide
example : accepted cleanup one = true := by decide
example : accepted both pair = true := by decide
example : accepted early one = true := by decide
example : accepted guarded pair = true := by decide
example : accepted handoff onFailure = true := by decide
example : accepted mixed transaction = true := by decide
example : accepted immediate direct = true := by decide

/-- The certificate includes every success and failure branch. -/
def certified : Verified cleanups mixed transaction := (verify cleanups mixed transaction 350).get
  (by decide)

example {pc t row : Nat} {s out : State} {blk : Block} (ran : At cleanups mixed pc s)
    (found : mixed.decl.body.blocks[pc]? = some blk) (done : block cleanups mixed blk s = some out)
    (raised : blk.term = .raise row t) :
    out.history.reverse = [⟨slot 1, .masked⟩, ⟨slot 0, .masked⟩] ∧
      deliveredIds mixed.decl.body t out.store = [] ∧ out.masks = [] := by
  have safe := certified.discharged ran found done (t := t) (exit := .failure) (raised ▸ .failure row t)
  exact ⟨safe.ordered, safe.result, safe.restoredMask⟩

example {pc t : Nat} {s out : State} {blk : Block} (ran : At cleanups mixed pc s)
    (found : mixed.decl.body.blocks[pc]? = some blk) (done : block cleanups mixed blk s = some out)
    (returned : blk.term = .ret t) :
    out.history.reverse = [⟨slot 0, .masked⟩] ∧
      deliveredIds mixed.decl.body t out.store = [slot 1] ∧ out.masks = [] := by
  have safe := certified.discharged ran found done (t := t) (exit := .success) (returned ▸ .success t)
  exact ⟨safe.ordered, safe.result, safe.restoredMask⟩

-- Reversing the registrations, unmasking a deferred invocation or
-- converting an error-only transfer to an unconditional one is detected.
example : accepted both {deferred := [.always 1, .always 0]} = false := by decide
example : accepted cleanup direct = false := by decide
example : accepted mixed pair = false := by decide
example : accepted handoff one = false := by decide

private def rewriteOps (d : ResourceProc) (rewrite : Op → List Op) : ResourceProc :=
  let b := d.decl.body
  let blocks := b.blocks.map fun blk => {blk with ops := blk.ops.flatMap rewrite}
  {d with decl := {d.decl with body := {b with blocks := blocks}}}

private def unmatched := rewriteOps cleanup fun op => match op with
  | .intrinsic _ .unwindEnd _ => []
  | other => [other]

private def doubled := rewriteOps cleanup fun op => match op with
  | .call .. => [op, op]
  | other => [other]

private def wrongField := rewriteOps finish fun op => match op with
  | .read dst ⟨⟨root, [.field 0]⟩, how, rel⟩ => [.read dst ⟨⟨root, [.field 1]⟩, how, rel⟩]
  | other => [other]

example : accepted unmatched one = false := by decide
example : accepted doubled one = false := by decide
example : (verify [wrongField] cleanup one 350).isSome = false := by decide
example : (verify [{finish with record := 999}] cleanup one 350).isSome = false := by decide

end Blood.Compiler.Cleanup.Tests
