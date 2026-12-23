import Blood.Compiler.Infer.Union.Decide

namespace Blood.Compiler.Infer.Rule
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Fallible Stmt Transfer thenDo dropBindings)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {lib : Library} {p : Pairing} {a : Arena}

theorem labels_exact (linked : Implements lib) (i : Inputs) (a : Arena) (p : Pairing)
    (loses : Bool) {o co : Origin} {pk ck : Constraint}
    (hp : p.high.slot = .unbound o pk) (hc : p.low.slot = .unbound co ck) :
    let env := (ck, o.site, o.reason, pk, i.locals a p loses)
    labels.run (runtime lib) 0 env = some (i.decision a p, env) := by
  dsimp only
  have failed := mismatch_exact lib i a p loses o pk ck
  simp only [runtime] at failed
  rw [Inputs.decision, Pairing.plan_unbound hp hc]
  cases hit : pk.join ck with
  | none =>
    simp [labels, Fallible.run, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
      runtime, meaning, invoke, read, resolve, Ref.get, linked.join, hit, failed]
  | some joined =>
    by_cases eq : joined = pk <;>
      simp [labels, Fallible.run, Fallible.pop, dropBindings, Prove.Source.Typed.Term.eval,
        Prove.Source.Typed.Actuals.eval, runtime, meaning, binary, unary, invoke, read, resolve,
        Ref.get, linked.join, hit, eq]

/-- Evaluate both ordered matches. Either non-unbound state selects
the unchanged parent arm without invoking the kind join. -/
theorem select_exact (linked : Implements lib) (i : Inputs) (loses : Bool)
    (loaded : p.Loaded a) :
    selectParent.run (runtime lib) 0 (i.locals a p loses) =
      some (i.decision a p, i.locals a p loses) := by
  have hp := (Rows.read_iff.mp loaded.parent).1
  have hc := (Rows.read_iff.mp loaded.child).1
  simp [selectParent, Fallible.run, Prove.Source.Typed.Term.eval, runtime, meaning, read, resolve,
    Ref.get, unary, binary, Inputs.locals, Inputs.positionsEnv, Inputs.rootsEnv, hp]
  cases parentSlot : p.high.slot with
  | link | bound =>
    simp [select, Inputs.decision, Pairing.plan, parentSlot]
    rfl
  | unbound o pk =>
    cases childSlot : p.low.slot with
    | link | bound =>
      simp [select, Inputs.decision, Pairing.plan, parentSlot, hc, childSlot, prepend, Fallible.pop,
        dropBindings]
      rfl
    | unbound co ck =>
      have label := labels_exact linked i a p loses parentSlot childSlot
      simp only [Inputs.locals, Inputs.positionsEnv, Inputs.rootsEnv, runtime, meaning] at label
      simp [select, prepend, Fallible.pop, dropBindings, hc, childSlot, label]

end Blood.Compiler.Infer.Rule
