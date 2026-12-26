import Blood.Prove.Source.Typed.Control.Query
import Blood.Compiler.Infer.Unify.Step.Model

namespace Blood.Compiler.Infer.Tests.Queries
open Unify
open Unify.Source (Scope read seen)
open Prove.Source.Typed.Control (Query Routine)

private abbrev scope : Scope := [("seen", .memo), ("node", .node)]

/-- The first successful arm or default can produce a value. The
mutable argument is visible to a call under a pattern binding. -/
private def inspect : Query Step.actions scope :=
  .casesOf (read "node") <|
  .cons (.element .slice "x")
    (.andGuard (.after (.matchTag (read "node") (.element .slice "y"))
      (.two .same (read "x") (read "y"))) (.call (.spend seen))) <|
  .cons .anyNode (.matchesGuard (.matchTag (read "node") .never)) .nil

private def check : Routine (Query.actions Step.actions) scope (some .bool) where
  visibility := .priv
  name := "check"
  passing := Step.passing
  body := .resultEffect rfl (.ask inspect)

private def runtime := Step.runtime (Step.imports (solve 0))

/-- The operation spends a slot even when it returns false. -/
example (rest : List Pair) : check.runMut (Query.runtime runtime) 0 (⟨1, rest⟩, .slice 4, ()) =
    some (false, ⟨0, rest⟩, .slice 4, ()) := by rfl

/-- The fallback has no effects. -/
example (m : Memo) : check.runMut (Query.runtime runtime) 0 (m, .never, ()) =
    some (true, m, .never, ()) := by rfl

/-- An unavailable call is fatal only on a path that evaluates it. -/
example (m : Memo) :
    let missing := Step.runtime { Step.imports (solve 0) with spend := fun _ => none }
    let cond : Query Step.actions scope :=
      .andGuard (.matchTag (read "node") (.element .slice "x")) (.call (.spend seen))
    cond.run missing (m, .bool, ()) = some (false, m, .bool, ()) ∧
    cond.run missing (m, .slice 0, ()) = none := by exact ⟨rfl, rfl⟩

/-- Earlier iterations run. The failed iteration's update survives
and the later unavailable call is unreachable. -/
example :
    let step := fun (i s : Nat) => if i < 4 then some (decide (i < 3), s + i) else none
    Query.all step 2 5 0 = some (false, 5) ∧ Query.all step 4 1 0 = none ∧
      Query.all step 4 0 0 = some (true, 0) := by exact ⟨rfl, rfl, rfl⟩

end Blood.Compiler.Infer.Tests.Queries
