import Blood.Compiler.Scope.Safety
import Tests.Fixtures

namespace Blood.Compiler.Scope.Tests
open Fixtures

private def accepted (p : ScopedProc) := (verify p 120).isSome

example : scopes.length = 6 ∧ (scopes.flatMap (·.proc.literals)).length = 8 := by decide
example : scopes.all accepted = true := by decide

private def observe (p : ScopedProc) : Option Nat := do
  let v ← verify p 120
  return (← v.final.values (.temp v.plan.result)).val

example : observe readBeforeExit = some 1 := by decide
example : observe changeOther = some 2 := by decide
example : observe capturePair = some 3 := by decide

/-- The graph with two workers in independent frames. -/
def separate : Verified framePair := (verify framePair 120).get (by decide)

-- The theorem holds for a worker suspended at an arbitrary code position,
-- regardless of where the parent pauses between actions.
example {before after : List Command} (cut : separate.plan.actions = before ++ after)
    {s : State} (ran : run before initial = some s) {c : Child} (mem : c ∈ s.children)
    {k : Nat} {st : Machine.State} (extra : Nat)
    (prior : Machine.run c.job.worker.body k
      (Machine.start c.job.worker.body (c.job.worker.memory c.job.original)) = some st) :
    ∃ out, Machine.run c.job.worker.body extra st = some out ∧
      Machine.Safe c.job.worker.body (c.job.worker.memory c.job.original) out := by
  obtain ⟨_, eq, _, safe⟩ := separate.cut cut
  cases eq.symm.trans ran
  obtain ⟨out, did, _, valid⟩ := safe.resume_worker mem extra prior
  exact ⟨out, did, valid⟩

private def change (rewrite : List Op → List Op) : ScopedProc :=
  let proc := cancelThenExit.proc
  let d := proc.outer
  let b := d.body
  let blocks := b.blocks.map fun blk => {blk with ops := rewrite blk.ops}
  {cancelThenExit with proc := {proc with outer := {d with body := {b with blocks := blocks}}}}

-- Insert a parent action after cancellation but before scope exit.
private def beforeJoin (ops : List Op) (extra : List Op) :=
  ops.take 10 ++ extra ++ ops.drop 10

private def premature := change fun ops => beforeJoin ops ((ops.drop 12).take 2)
private def duplicated := change fun ops => beforeJoin ops ((ops.drop 8).take 2)
private def cleared := change fun ops => beforeJoin ops [.scopeEnd [0]]
private def unjoined := change fun ops => ops.take 10 ++ ops.drop 12
private def unconsumed := change fun ops => ops.take 8 ++ ops.drop 10

-- Successful decoding isolates each protocol rejection from syntax errors.
private def blocked (p : ScopedProc) : Bool := (decode p 120).isSome && !accepted p

example : blocked premature = true := by decide
example : blocked duplicated = true := by decide
example : blocked cleared = true := by decide
example : blocked unjoined = true := by decide
example : blocked unconsumed = true := by decide

-- The client cannot change the role of the resolved cancellation function.
private def mislinked :=
  {cancelThenExit with roles := cancelThenExit.roles.map fun r =>
    if r = TaskRole.cancel then TaskRole.join else r}

example : (decode mislinked 120).isSome = false := by decide

end Blood.Compiler.Scope.Tests
