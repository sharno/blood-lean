import Blood.Compiler.Return
import Tests.Fixtures

namespace Blood.Compiler.Tests.Calls
open Fixtures Compiler.Calls

private def check (d : Decl) := certify linked 120 linked.length d
private def sources (d : Decl) := (check d).map Subtype.val

example : linked.all (fun d => (check d).isSome) = true := by decide

private def field (i : Nat) : Borrow := ⟨[], .storage ⟨.local 0, [.field i]⟩⟩
example : sources leafB = some [field 1] := by decide
example : sources relay = some [field 1] := by decide
example : sources relayAgain = some [field 1] := by decide
example : sources nestedField = some [⟨[], .storage ⟨.local 0, [.field 0, .field 1]⟩⟩] := by decide
example : sources pickSwap = some [field 1] := by decide
example : sources relayHeld = some [⟨[], .held (slot 0)⟩] := by decide
example : sources reversedViews = some [
    ⟨[.field 0], .held (slot 1)⟩, ⟨[.field 1], .held (slot 0)⟩] := by decide
example : sources viaArray = some [
    ⟨[.element], .storage ⟨.local 0, [.field 0]⟩⟩,
    ⟨[.element], .storage ⟨.local 0, [.field 1]⟩⟩] := by decide
example : (sources relayChoice).any (fun ls => decide (field 0 ∈ ls ∧ field 1 ∈ ls)) = true := by
  decide

-- Broad summaries can be narrowed to all actual alternatives. Omitting
-- even one reachable branch or changing a held origin to storage fails.
private def claims (d : Decl) (rows : List Source) : Decl :=
  { d with body := { d.body with origins := [[⟨[], .view, rows⟩]] } }

example : (check (claims relay [.storage 0 [.field 1]])).isSome = true := by decide
example : (check (claims relay [.storage 0 [.field 0]])).isSome = false := by decide
example : (check (claims relayChoice [.storage 0 [.field 0]])).isSome = false := by decide
example : (check (claims relayHeld [.storage 0 []])).isSome = false := by decide
example : (check (claims pickSwap [.storage 1 []])).isSome = false := by decide

-- All direct accesses are reads. The write in the helper still counts.
private def missingChange : Decl :=
  { writeNested with body := { writeNested.body with changes := [[]] } }
example : missingChange.body.checkEffects = true := by decide
example : (check missingChange).isSome = false := by decide
example : (certify [relay] 120 2 relay).isSome = false := by decide
example : (certify [leafB, leafB] 120 2 relay).isSome = false := by decide
example : (certify linked 120 2 relayAgain).isSome = false := by decide
example : (certify linked 120 3 relayAgain).isSome = true := by decide

-- A copied argument can feed a numeric function, but a borrow of that
-- temporary cannot reach the caller.
example : (Forward.mk 0 [⟨0, [], 0, .scalar⟩] 1).loan (.storage (slot 0)) = none := by decide

private def checkedAgain := (check relayAgain).get (by decide)
private def onlyArg : Forward := ⟨1, [⟨0, [], 0, .shared⟩], 1⟩
private theorem bind (a : Arguments) : onlyArg.Binds a a := by
  intro i w hit
  cases i <;> simp [onlyArg] at hit
  subst w
  simp [Wire.path]

-- A real two-call execution prefix, for an arbitrary actual receiver.
private theorem reaches (a : Arguments) : Entered linked relayAgain a leafB a :=
  .more (.more .here (f := onlyArg) (child := relay) (by decide) (by decide) (bind a))
    (f := onlyArg) (by decide) (by decide) (bind a)

example (a : Arguments) {i t : Nat} {s out : Store Place} {blk : Block}
    (ran : Arrives leafB.body runBlock (leafB.body.start id) i s)
    (found : leafB.body.blocks[i]? = some blk) (step : runBlock blk s = some out)
    (returned : blk.term = .ret t) :
    leafB.body.restored out = true ∧
    ∃ l dst, Store.fetch (temp t) out = some (.loan l) ∧ Survives leafB.body out l ∧
      Delivered relayAgain a a checkedAgain.val ⟨[], l⟩ dst :=
  (reaches a).view checkedAgain.property (by decide) ran found step returned (elem := 2) (by decide)

end Blood.Compiler.Tests.Calls
