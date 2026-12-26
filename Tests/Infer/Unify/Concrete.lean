import Blood.Compiler.Infer.Unify.Concrete.Execute
import Tests.Infer.Unify.ConcreteSource
import Tests.Infer.Unify.Helpers
import Tests.Infer.Unify.Nominal
import Tests.Infer.Unify.Vectors

namespace Blood.Compiler.Infer.Tests
open Unify
open Occurs (State)
open Prove.Source.Typed.Control (Fallible Runtime)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

/-- The constructor vocabulary also names these three pure imports.
Use the checked declarations for each call. -/
def checkedMake {Γ : Source.Scope} {k : Source.Kind} :
    Source.Make Γ k → Step.Env Γ → Option (Source.Value k)
  | .strip, (ns, id, rel, ()) => stripView ns id rel
  | .nominal, (sigs, p, q, ()) => sameNominal sigs p q
  | .binders, (ps, qs, ()) => sameBinders ps qs
  | .fresh, env => Source.make .fresh env
  | .pair, env => Source.make .pair env
  | .diff k, env => Source.make (.diff k) env
  | .cycle, env => Source.make .cycle env

theorem checkedMake_eq : @checkedMake = @Source.make := by
  funext Γ k op env
  cases op with
  | strip => exact stripView_eq ..
  | nominal => exact sameNominal_eq ..
  | binders => exact sameBinders_eq ..
  | fresh | pair | diff | cycle => rfl

/-- The same child implementation is passed to the scalar and both
vector calls. The vector routines use only the child field. -/
def vectors (go : Go) : Concrete.Library where
  child := go
  list := unifyList (Step.imports go)
  params := unifyParams (Step.imports go)

theorem vectors_ready (go : Go) : Concrete.Ready (vectors go) where
  list g s m _ _ h := unifyList_eq (Step.imports go) g s m .exact (Nat.le_of_eq h)
  params g s m _ _ h := unifyParams_eq (Step.imports go) g s m (Nat.le_of_eq h)

/-- Pure primitives have the same signatures regardless of whether a
call is interpreted directly or enters a checked declaration. -/
abbrev PureCalls := {Γ : Source.Scope} → {k : Source.Kind} →
  Source.Make Γ k → Step.Env Γ → Option (Source.Value k)

/-- Only the interpretation of the named calls varies. All other local
operations and both mutable receivers keep their original semantics. -/
def withCalls (go : Go) (calls : PureCalls) : Runtime Concrete.actions where
  toMeaning := { Source.meaning with invoke := calls }
  items := Empty.elim
  payload := (Concrete.runtime (vectors go)).payload
  act := (Concrete.runtime (vectors go)).act

/-- Run the complete declaration, exposing both mutable outputs. -/
def compareWith (go : Go) (calls : PureCalls) : Go := fun s m g =>
  (Concrete.code.checked .priv "infer_unify_concrete" Step.passing concreteText
    (withCalls go calls) 0 (Concrete.initial g s m)).map fun (answer, post) =>
      ⟨answer, post.1, post.2.2.2.1⟩

/-- The guards themselves use the checked binder and nominal tests. -/
def concrete (go : Go) : Go := compareWith go checkedMake

theorem concrete_eq (go : Go) : concrete go = Step.concrete go := by
  refine (congrArg (compareWith go) checkedMake_eq).trans ?_
  refine Eq.trans ?_ (Concrete.execute_eq _ (vectors_ready go))
  funext s m g
  unfold compareWith Fallible.checked
  rw [ite_eq_left concrete_source]
  rfl

/-- At every depth of recursion, compare concrete heads through the
checked declaration and charge the checked cache allowance. -/
def structural (go : Go) : Step.Library :=
  { Step.imports go with
    spend := memoizePair
    compare := fun
      | .child => go
      | .concrete => concrete go }

theorem structural_eq : structural = Step.imports := by
  funext go
  rw [structural, concrete_eq, ← allowance_import go]
  rfl

theorem structural_recurse (n : Nat) : recurse structural n = solve n := by
  rw [structural_eq, recurse_eq]

/-- The newly linked path preserves the full projection of every
native transaction, including errors after one or more child writes. -/
theorem structural_native {x : Unify.Sample} (member : x ∈ Fixtures.equations) :
    unify (recurse structural 16) x.before x.goal = some x.expected ∧
    Outcome x.before x.goal x.expected := by
  rw [structural_eq]
  exact checked_native member

/-- No hypothesis about the number, arity or kind of concrete nodes
has been added to the public correctness result. -/
theorem structural_total {s : State} {g : Goal} {depth : Nat} (ok : Sound g.nodes s)
    (clean : s.arena.table.Clean) (room : s.arena.table.marks.length + 1 < 2^64)
    (enough : budget g.nodes ≤ depth) :
    ∃ out, unify (recurse structural depth) s g = some out ∧ Outcome s g out := by
  rw [structural_recurse]
  exact unify_total ok clean room enough

/-- Execute the same recursive program with the parsed row_at implementation. -/
theorem with_signatures {s : State} {g : Goal} (table : Nominal.Table)
    (ok : Sound g.nodes s) (clean : s.arena.table.Clean)
    (room : s.arena.table.marks.length + 1 < 2^64) :
    ∃ out, unify (recurse structural (budget g.nodes)) s { g with sigs := Signatures.checked table } =
      some out ∧ Outcome s { g with sigs := table.lookup } out := by
  rw [Signatures.checked_eq]
  exact structural_total ok clean room (Nat.le_refl _)

end Blood.Compiler.Infer.Tests
