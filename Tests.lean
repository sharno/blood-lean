import Blood
import Tests.Cycles
import Tests.LiveGraph
import Tests.CompilerEffects
import Tests.CompilerTyping
import Tests.CompilerSafety
import Tests.CompilerPackages
import Tests.CompilerIndices
import Tests.CompilerMachine
import Tests.CompilerLink
import Tests.CompilerCalls
import Tests.CompilerExits
import Tests.Region
import Tests.Callback
import Tests.CallbackView
import Tests.Cleanup
import Tests.Ownership.Executions
import Tests.Ownership.Controls
import Tests.Ownership.Snapshots
import Tests.Scope
import Tests.Witness
import Tests.WitnessSource
import Tests.Interval
import Tests.Signed
import Tests.Surface
import Tests.Surface.ControlValues
import Tests.Surface.Bindings
import Tests.Surface.Forward
import Tests.SurfaceGraph
import Tests.BlockOrder
import Tests.BlockSource
import Tests.Overlap
import Tests.Overlap.Bridge
import Tests.Own.Decisions
import Tests.Signature.Lookup
import Tests.Signature.Discovery
import Tests.Flow.Fallback
import Tests.Vacancies.Examples
import Tests.Numbers.Controls
import Tests.BIR.Stores.Controls
import Tests.BIR.Wire.Controls
import Tests.BIR.Wire.Mutations
import Tests.BIR.Ownership.Mutations
import Tests.BIR.Ownership.RecordControls
import Tests.BIR.Ownership.PackageControls
import Tests.BIR.Scalar.Basic
import Tests.BIR.Scalar.Exports
import Tests.BIR.Scalar.Current
import Tests.BIR.Scalar.Smoke
import Tests.BIR.Scalar.Optimizations
import Tests.Infer.TrailCases
import Tests.Infer.Resolve
import Tests.Infer.Loops
import Tests.Infer.Union.Controls
import Tests.Infer.Occurs.Cross
import Tests.Infer.Bind.Cross
import Tests.Infer.Unify.Controls
import Tests.Infer.Unify.Queries
import Tests.Infer.Unify.Cross
import Tests.Infer.Unify.Correct
import Tests.Infer.Unify.Recurse
import Tests.Infer.Unify.Vectors
import Tests.Infer.Unify.Helpers
import Tests.Infer.Unify.Signatures
import Tests.Infer.Unify.Nominal
import Tests.Infer.Unify.Concrete
import Tests.Infer.Unify.Primitives
import Tests.Infer.Unify.Transaction
import Tests.Infer.Unify.ProbeControls
import Tests.Infer.Unify.Replay
import Tests.Infer.Fresh.Growth
import Tests.Infer.Fresh.Execute
import Tests.Infer.Intern.Allocate
import Tests.Infer.Intern.Collision
import Tests.Infer.Intern.Loops
import Tests.Infer.Intern.Borrow
import Tests.Infer.Intern.Checked
import Tests.Infer.Intern.Replay
import Tests.Infer.Zonk.Cases
import Tests.Infer.Zonk.Pipeline
import Tests.Types.Replay
import Tests.Types.Walk
import Tests.Types.Views
import Tests.Types.Linked
import Tests.Types.Copy
import Tests.Numeric
import Tests.Kernel.Limits
import Tests.Control
import Tests.Kernel.Coverage
import Tests.Constraints
import Tests.Stamped
import Tests.LLVMProof
import Tests.LLVMArithmetic
import Tests.Translation
import Tests.Batch
import Tests.Exports.Proof
import Tests.Validate
import Tests.MoreGraphs

namespace Blood.Tests

private def name : Field := ⟨"name"⟩
private def score : Field := ⟨"score"⟩
private def game : Field := ⟨"game"⟩

-- The same caller and mutable parameter, with two different callees.
private def advance : Program 1 := fun _ => .write [score]
private def rename : Program 1 := fun _ => .write [name]
private def update : Cmd 1 := .call 0 []
private def scoreOnly : Summary 1 := fun _ => [[score]]

example : accepts advance scoreOnly update [name] = true := by decide
example : accepts rename (fun _ => [[name]]) update [name] = false := by decide
example : validate rename scoreOnly = false := by decide
example : accepts advance scoreOnly update [] = false := by decide
example : accepts advance scoreOnly update [score, name] = false := by decide
example : accepts advance scoreOnly (.call 0 [game]) [game, name] = true := by decide
example : accepts advance scoreOnly (.call 0 [game]) [game] = false := by decide

-- An overestimate is valid but can cost precision.
example : validate advance (fun _ => [[]]) = true := by decide
example : accepts advance (fun _ => [[]]) update [name] = false := by decide

-- The first function calls the second on a nested receiver. The second can recur.
private def nested : Program 2
  | 0 => .call 1 [game]
  | 1 => .choice (.write [score]) (.seq (.write [score]) (.call 1 []))

private def nestedWrites : Summary 2
  | 0 => [[game, score]]
  | 1 => [[score]]

example : accepts nested nestedWrites (.call 0 []) [game, name] = true := by decide
example : accepts nested nestedWrites (.call 0 []) [game, score] = false := by decide
example : validate nested (fun _ => []) = false := by decide
example : validate nested (fun _ => [[score]]) = false := by decide

-- A change hidden in either branch must be included, even under mutual recursion.
private def alternating : Program 2
  | 0 => .call 1 []
  | 1 => .choice (.call 0 []) (.write [name])

example : validate alternating (fun _ => [[score]]) = false := by decide
example : validate alternating (fun _ => [[name]]) = true := by decide

-- Exhibit a real execution and an actual change. This rules out a vacuous
-- test where the checker accepts but no matching write can take place.
private def fields (key : Field) : Option Value :=
  if key = name then some (.scalar 42) else if key = score then some (.scalar 0) else none

private def scored : Value :=
  .record fun key => if key = score then some (.scalar 1) else fields key

example : scored.read [name] = some (.scalar 42) ∧ scored.read [score] = some (.scalar 1) := by
  have run : Trace advance [([], update)] [[score]] :=
    .step .call (.step .write .stop)
  have effects : ApplyWrites (.record fields) [[score]] scored :=
    .cons (.field (child := .scalar 0) rfl .replace) .done
  have ok : accepts advance scoreOnly update [name] = true := by decide
  rw [view_preserved ok run effects]
  exact ⟨rfl, rfl⟩

private def other : Field := ⟨"other"⟩
private def temp : Field := ⟨"temp"⟩

-- Function 0 forwards pick(b.name, a.name). Both results stay possible,
-- even though the caller will only see one of them.
private def pick : Views 2 2
  | 0 => .call 1 fun i => if i = 0 then ⟨.param 1, [name]⟩ else ⟨.param 0, [name]⟩
  | 1 => .choice (.borrow ⟨.param 0, []⟩) (.borrow ⟨.param 1, []⟩)

private def both : Origins 2 2
  | 0 => [⟨0, [name]⟩, ⟨1, [name]⟩]
  | 1 => [⟨0, []⟩, ⟨1, []⟩]

private def players : Fin 2 → Path
  | 0 => [game]
  | 1 => [other]

private def checkPick := checkReturn pick both 0 players advance scoreOnly

example : validateOrigins pick both = true := by decide
example : validateOrigins pick (fun f => (both f).take 1) = false := by decide
example : validateOrigins pick (fun f => if f = 0 then [⟨0, [name]⟩] else both f) = false := by
  decide
example : lenders (both 0) players = [[game, name], [other, name]] := by decide
example : checkPick [.run (.call 0 [game]), .use] = true := by decide
example : checkPick [.run (.write [game, name]), .use] = false := by decide
example : checkPick [.run (.write [other, name]), .use] = false := by decide
example : checkPick [.run (.write [other]), .use] = false := by decide
example : checkPick [.use, .leave game, .use] = false := by decide
example : checkPick [.use, .leave other, .use] = false := by decide
example : checkPick [.leave temp, .use, .leave game, .run (.write [other])] = true := by decide
example : checkPick [.leave game, .leave other] = true := by decide
example : checkPick [.use, .run (.write [game, name])] = true := by decide
example : checkPick [.use, .run (.write [game, name]), .use] = false := by decide
example : checkReturn pick both 0 players rename scoreOnly [.run (.call 0 [game]), .use] =
    false := by decide

-- A direct local and a local passed through an identity function both
-- escape their frames. A callee may still ignore its local argument.
private def escape : Views 2 1
  | 0 => .call 1 fun _ => ⟨.frame, [name]⟩
  | 1 => .borrow ⟨.param 0, []⟩

private def ignored : Views 2 2
  | 0 => .call 1 fun i => if i = 0 then ⟨.frame, []⟩ else ⟨.param 0, []⟩
  | 1 => .borrow ⟨.param 1, []⟩

example : validateOrigins (n := 1) (k := 1) (fun _ => .borrow ⟨.frame, []⟩)
    (fun _ => [⟨0, []⟩]) = false := by decide
example : validateOrigins escape (fun _ => [⟨0, []⟩, ⟨0, [name]⟩]) = false := by decide
example : validateOrigins ignored (fun i => [⟨i, []⟩]) = true := by decide

-- The receiver path precedes the callee's projection in the returned address.
private def project : Views 2 1
  | 0 => .call 1 fun _ => ⟨.param 0, [game]⟩
  | 1 => .borrow ⟨.param 0, [name]⟩

example : validateOrigins project
    (fun i => [⟨0, if i = 0 then [game, name] else [name]⟩]) = true := by decide
example : validateOrigins project
    (fun i => [⟨0, if i = 0 then [name, game] else [name]⟩]) = false := by decide

-- Recursion through two functions cannot hide a reachable source.
private def recurse : Views 2 1
  | 0 => .call 1 fun i => ⟨.param i, []⟩
  | 1 => .choice (.call 0 fun i => ⟨.param i, []⟩) (.borrow ⟨.param 0, [name]⟩)

example : validateOrigins recurse (fun _ => [⟨0, [name]⟩]) = true := by decide
example : validateOrigins recurse (fun _ => []) = false := by decide

private def locals (key : Field) : Option Value :=
  if key = game ∨ key = other then some (.record fields) else some (.scalar 0)

private def memory : Owner → Value
  | .caller => .record locals
  | .frame _ => .record fields

private def chosen : Address := ⟨.caller, [game, name]⟩
private theorem picked : Returns pick memory 0 (incoming players) (pick 0) chosen (.scalar 42) :=
  .call (.right (.borrow rfl))

-- Two uses separated by a nested write and an unrelated scope exit.
-- The second use still sees the original value, then its owner can expire.
private def schedule : List (Event 1) :=
  [.use, .run (.call 0 [game]), .leave temp, .use, .leave game]

example : ∃ result, Observes advance chosen (memory .caller) schedule result ∧
    result = some (.scalar 42) := by
  let updated := Value.record fun key => if key = game then some scored else locals key
  have run : Trace advance [([], .call 0 [game])] [[game, score]] :=
    .step .call (.step .write .stop)
  have edit : ApplyWrites (memory .caller) [[game, score]] updated :=
    .cons (.field (child := .record fields) rfl (.field (child := .scalar 0) rfl .replace)) .done
  have seen : Observes advance chosen (memory .caller) schedule
      (observe chosen (updated.expire temp)) := .later (.run run edit (.leave .here))
  have ok : checkReturn pick both 0 players advance scoreOnly schedule = true := by decide
  exact ⟨_, seen, lifetime_safe ok picked seen⟩

-- The unchecked semantics can witness both kinds of dangling read.
example : Observes advance chosen (memory .caller) [.leave game, .use] none :=
  .leave .here

example : ∃ addr, Returns escape memory 0 (incoming fun _ => [game]) (escape 0) addr (.scalar 42)
    ∧ Observes advance addr (memory .caller) [.use] none :=
  ⟨⟨.frame 0, [name]⟩, .call (.borrow rfl), .here⟩

end Blood.Tests

namespace Blood.Moves.Tests

private def a : Field := ⟨"a"⟩
private def b : Field := ⟨"b"⟩
private def keys : Fields := ⟨a, b, by decide⟩
private def pair : Tree Nat := .pair keys (.atom 1) (.atom 2)
private def start : Frame Nat := ⟨pair, [], []⟩
private def success : Flow := .exit .success
private def failure : Flow := .exit .failure

private def read (p : Path) := Flow.next (.atPath .read p)
private def take (p : Path) := Flow.next (.atPath .take p)
private def fill (p : Path) := Flow.next (.atPath .fill p)

-- Moving one field leaves the sibling usable but prevents a whole-record read.
example : check (take [a] (read [b] (fill [a] success))) start.erase = true := by decide
example : check (take [a] (read [a] (fill [a] success))) start.erase = false := by decide
example : check (take [a] (read [] (fill [a] success))) start.erase = false := by decide
example : check (take [a] (take [a] (fill [a] (fill [a] success)))) start.erase = false := by
  decide
example : check (take [a] (fill [a] (read [] success))) start.erase = true := by decide
example : check (take [a] (.next .consume success)) start.erase = false := by decide

-- Rule 9. Even with a spare atom, a moved parent has no addressable children.
example : check (take [] (fill [] success)) start.erase = true := by decide
example : check (take [] (.next .consume (fill [a] success)))
    (Frame.mk pair [.atom 3] []).erase = false := by decide

-- The same obligation applies on a failure edge as on a normal return.
example : check (take [a] (.branch (fill [a] success) (fill [a] failure))) start.erase =
    true := by decide
example : check (take [a] (.branch (fill [a] success) (.next .consume failure))) start.erase =
    false := by decide
example : check (take [a] (take [b] (fill [a] (fill [b] success)))) start.erase =
    true := by decide

-- Move the old field out to a sink and transfer an owned argument into the hole.
private def replaceA := take [a] (.next .consume (fill [a] success))
private def withSpare : Frame Nat := ⟨pair, [.atom 3], []⟩
example : check replaceA withSpare.erase = true := by decide
example : check replaceA (Frame.mk pair [pair] []).erase = false := by decide
example : check (fill [a] success) withSpare.erase = false := by decide
example : check success withSpare.erase = false := by decide
example : check (.next .consume failure) withSpare.erase = true := by decide
example : check (.next .consume (.next .consume success)) withSpare.erase = false := by decide
example : check (.branch (.next .consume success) failure) withSpare.erase = false := by decide
example : run replaceA (fun _ => true) withSpare =
    some (.success, ⟨.pair keys (.atom 3) (.atom 2), [], [1]⟩) := rfl

-- Swapping equal-shaped leaves is invisible to the checker, but preserves
-- both distinct runtime identities in their new positions.
private def swapAB := take [a] (take [b] (fill [a] (fill [b] success)))

example : run swapAB (fun _ => false) start =
    some (.success, ⟨.pair keys (.atom 2) (.atom 1), [], []⟩) := rfl

private def either := Flow.branch replaceA (.next .consume failure)

example (choices : Nat → Bool) :
    ∃ tag final, run either choices withSpare = some (tag, final) ∧
      (final.root.ids ++ final.spent).count 3 = 1 ∧
      (final.root.ids ++ final.spent).count 4 = 0 := by
  have ok : check either withSpare.erase = true := by decide
  obtain ⟨tag, final, ran, _, _, _, count⟩ := linear_exit ok (by decide) choices
  exact ⟨tag, final, ran, count 3, count 4⟩

-- A nested transfer into a sink spends every leaf exactly once.
private def nestedStart : Frame Nat :=
  ⟨.pair keys pair (.atom 3), [.pair keys (.atom 4) (.atom 5)], []⟩

example : check replaceA nestedStart.erase = true := by decide
example : run replaceA (fun _ => true) nestedStart =
    some (.success, ⟨.pair keys (.pair keys (.atom 4) (.atom 5)) (.atom 3), [], [1, 2]⟩) := rfl

-- Borrow b across a transfer of a. Restoring a borrowed field before the
-- next read does not make taking it legal in the first place.
private def borrowB : Views 1 1 := fun _ => .borrow ⟨.param 0, [b]⟩
private def fromB : Origins 1 1 := fun _ => [⟨0, [b]⟩]
private def withB := checkBorrowed borrowB fromB 0 (fun _ => [])

example : withB replaceA withSpare.erase = true := by decide
-- anomalyco/blood#1187. A helper returns a view of b. Taking and
-- refilling a is safe even when the view is read while a is empty.
example : withB (take [a] (read [b] (fill [a] success))) start.erase = true := by decide
example : withB (take [b] (fill [b] success)) start.erase = false := by decide
example : withB (take [] (fill [] success)) start.erase = false := by decide
example : withB (read [] success) start.erase = true := by decide
example : withB (take [a] failure) start.erase = false := by decide
example : withB (.branch success swapAB) start.erase = false := by decide

private def initial : Owner → Value := fun _ =>
  .record fun key => if key = a then some (.scalar 1)
                    else if key = b then some (.scalar 2) else none

example : ∃ mid, Prefix replaceA withSpare mid ∧ mid.root.full = false ∧
    mid.root.observe [b] = some (.scalar 2) := by
  let mid : Frame Nat := ⟨.pair keys (.hole .atom) (.atom 2), [.atom 1, .atom 3], []⟩
  have prefixRun : Prefix replaceA withSpare mid := .next rfl .stop
  have ok : checkBorrowed borrowB fromB 0 (fun _ => []) replaceA withSpare.erase = true :=
    by decide
  have returned : Returns borrowB initial 0 (incoming fun _ => []) (borrowB 0)
      ⟨.caller, [b]⟩ (.scalar 2) := .borrow rfl
  exact ⟨mid, prefixRun, rfl, (borrowed_moves_safe ok rfl returned).2 mid prefixRun⟩

end Blood.Moves.Tests
