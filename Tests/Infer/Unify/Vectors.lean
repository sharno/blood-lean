import Blood.Compiler.Infer.Unify.Vector.Binders
import Blood.Compiler.Infer.Unify.Vector.Execute
import Tests.Infer.Unify.Recurse

namespace Blood.Compiler.Infer.Tests
open Unify
open Unify.Vector (Params)
open Occurs (State)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- Lines 414–420, 479–481 and 483–485 of compiler/check/types/infer.blood. -/
def binderText := include_str "../../../bridge/upstream/infer_binders_same.blood"

/-- Type-vector comparison. -/
def listText := include_str "../../../bridge/upstream/infer_unify_list.blood"

/-- Parameter-type comparison, after the binder check. -/
def paramText := include_str "../../../bridge/upstream/infer_unify_params.blood"

theorem binder_source : Surface.parse binderText = some Vector.binders.erase := by decide +kernel

theorem list_source : Surface.parse listText =
    some (Vector.list.declare .priv "infer_unify_list" Step.passing) := by decide +kernel

theorem param_source : Surface.parse paramText =
    some (Vector.params.declare .priv "infer_unify_params" Step.passing) := by decide +kernel

/-- Execute the checked binder loop with two signature vectors. -/
def sameBinders (ps qs : Params) : Option Bool :=
  Vector.binders.checked binderText Source.meaning (ps, qs, ())

theorem sameBinders_eq (ps qs : Params) :
    sameBinders ps qs = some (decide (ps.map Prod.fst = qs.map Prod.fst)) := by
  have parsed : Vector.binders.reader binderText = some Vector.binders.erase := binder_source
  rw [sameBinders, Prove.Source.Typed.Function.checked_eq parsed, Vector.binders_eq]

/-- The short right-hand vector cannot reach a parameter comparison. -/
theorem sameBinders_length {ps qs : Params} (ok : sameBinders ps qs = some true) :
    ps.length = qs.length := by
  rw [sameBinders_eq, Option.some.injEq, decide_eq_true_eq] at ok
  simpa using congrArg List.length ok

/-- No parent type IDs are passed to either list routine. -/
def unifyList (lib : Step.Library) (s : State) (ns : List Ty) (sigs : Signatures) (m : Memo)
    (xs ys : List Nat) (rel : Types.Rel) : Option Result :=
  (Vector.list.checked .priv "infer_unify_list" Step.passing listText (Step.runtime lib) 0
    (s, ns, sigs, m, xs, ys, rel, ())).map fun (result, post) =>
      ⟨result, post.1, post.2.2.2.1⟩

/-- Every parameter type is compared exactly, even under an outer read. -/
def unifyParams (lib : Step.Library) (s : State) (ns : List Ty) (sigs : Signatures) (m : Memo)
    (ps qs : Params) : Option Result :=
  (Vector.params.checked .priv "infer_unify_params" Step.passing paramText (Step.runtime lib) 0
    (s, ns, sigs, m, ps, qs, ())).map fun (result, post) =>
      ⟨result, post.1, post.2.2.2.1⟩

variable (lib : Step.Library) (g : Goal) (s : State) (m : Memo)
  {xs ys : List Nat} {ps qs : Params}

theorem unifyList_eq (rel : Types.Rel) (enough : xs.length ≤ ys.length) :
    unifyList lib s g.nodes g.sigs m xs ys rel =
      siblings (lib.compare .child) g rel (Vector.items xs ys) s m := by
  unfold unifyList Fallible.checked
  rw [ite_eq_left list_source]
  change (Vector.list.exec (Step.runtime lib) 0 (Vector.listEnv g rel xs ys s m)).map _ = _
  rw [Fallible.exec, Vector.list_run lib g rel enough]
  cases siblings (lib.compare .child) g rel (Vector.items xs ys) s m with
  | none => rfl
  | some out =>
    obtain ⟨answer, _, _⟩ := out
    cases answer <;> rfl

theorem unifyParams_eq (enough : ps.length ≤ qs.length) :
    unifyParams lib s g.nodes g.sigs m ps qs =
      siblings (lib.compare .child) g .exact (Vector.parameters ps qs) s m := by
  unfold unifyParams Fallible.checked
  rw [ite_eq_left param_source]
  change (Vector.params.exec (Step.runtime lib) 0 (Vector.paramEnv g ps qs s m)).map _ = _
  rw [Fallible.exec, Vector.params_run lib g enough]
  cases siblings (lib.compare .child) g .exact (Vector.parameters ps qs) s m with
  | none => rfl
  | some out =>
    obtain ⟨answer, _, _⟩ := out
    cases answer <;> rfl

/-- The result type is submitted only after all parameters. -/
theorem signature_order (matched : sameBinders ps qs = some true) (x y : Nat) :
    Vector.follow (unifyParams lib s g.nodes g.sigs m ps qs) (fun post next =>
      lib.compare .child post next (g.atPair ⟨⟨x⟩, ⟨y⟩⟩ .exact)) =
    siblings (lib.compare .child) g .exact
      (Vector.items (ps.map Prod.snd ++ [x]) (qs.map Prod.snd ++ [y])) s m := by
  have equal := sameBinders_length matched
  rw [unifyParams_eq lib g s m (Nat.le_of_eq equal), Vector.result_last equal]

/-- The helper itself has no length guard. If an invalid caller reaches
an absent element, that is an unavailable execution, never a mismatch. -/
theorem short_vector :
    unifyList lib s g.nodes g.sigs m [0] [] .exact = none := by
  unfold unifyList Fallible.checked
  rw [ite_eq_left list_source]
  rfl

/-- Distinct parameter modes prevent the call even for the same type ID. -/
example (x : Nat) : sameBinders [(.view, x)] [(.move, x)] = some false := by
  rw [sameBinders_eq]
  rfl

end Blood.Compiler.Infer.Tests
