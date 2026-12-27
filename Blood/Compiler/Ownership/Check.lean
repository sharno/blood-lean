import Blood.Compiler.Ownership.Origins

namespace Blood.Compiler.Ownership
open Cleanup (State Action Event Schedule Sends step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}
variable {x : Subject} {path : List (Step Unit)} {l : Lender} {result row : Nat}
  {exit : Moves.Exit}

/-- A graph without consuming calls can transfer ownership freely.
For cleanup we also know the source schedule and any returned token. -/
inductive Duties where
  /-- Every owner must still be available at the exit. -/
  | transfer
  /-- Compare destructor order and the token in the payload. -/
  | scheduled (spec : Schedule)
deriving DecidableEq

/-- The source obligation never participates in a state transition. -/
def Duties.events (duty : Duties) (exit : Moves.Exit) : List Cleanup.Event :=
  match duty with
  | .transfer => []
  | .scheduled spec => spec.events exit

/-- The schedule describes the outgoing value alone. Retained
arguments may separately contain any number of live owners. -/
def Duties.payload (duty : Duties) (exit : Moves.Exit) (result : Nat) (s : State) : Bool :=
  match duty with
  | .transfer => true
  | .scheduled spec =>
    (Store.fetch (temp result) s.store).any fun cell => cell.ids == spec.delivered exit

/-- The signed mask type occurs only in linked cleanup graphs. -/
def Subject.supports (x : Subject) (ty : Ty) : Bool :=
  match x with
  | .plain b => b.supports ty
  | .linked _ d => d.decl.body.supports ty || ty == .int true 32

/-- Every formal has a meaningful initial ownership cell. Call slots,
the types of ordinary operands and the mask ABI are checked in decode. -/
def signature (x : Subject) : Bool :=
  let b := x.body
  b.layoutOK && b.checkEffects && b.types.all x.supports &&
    b.projections.all b.projectionOK &&
    (b.result :: b.locals ++ b.temps).all (fun i => decide (i < b.types.length)) &&
    b.parameters.all (fun p => (b.initialCell id p).present) &&
    b.blocks.all fun block => block.ops.all (fun op => (decode x op).isSome) &&
      b.termOK block.term

/-- Every structured exit discharges the same obligations, including
the termination of all mask scopes. Traps do not return to the caller. -/
def discharge (x : Subject) (duty : Duties) (term : Term) (s : State) : Bool :=
  let check := fun exit result =>
    s.masks.isEmpty && s.history.reverse == duty.events exit &&
    x.body.restored s.store && x.body.accounted result s.store &&
    output x.body term s && duty.payload exit result s
  match term with
  | .ret reg => check .success reg
  | .raise _ reg => check .failure reg
  | .branch .. | .jump _ | .trap => true
  | .unreachable => false

/-- Proof-carrying graph certificate. Reachability is checked once
over the product of the store, call history and mask stack. -/
structure Verified (x : Subject) (duty : Duties) where
  /-- Static checks over the whole program body. -/
  inputs : signature x = true
  /-- Start, progress, preservation and result shape. -/
  flow : Flow x.body (finishBlock x (examine x)) (beginState x) (discharge x duty)

/-- Fuel limits certificate search. The resulting theorem has no
fuel bound and holds also for finite prefixes of infinite runs. -/
def verify (x : Subject) (duty : Duties) (fuel : Nat) : Option (Verified x duty) := do
  if h : signature x then
    let flow ← Flow.certify x.body (finishBlock x (examine x)) (beginState x) (discharge x duty) fuel
    return ⟨h, flow⟩
  else none

variable {duty : Duties}

theorem Verified.layout (v : Verified x duty) : x.body.layoutOK = true := by
  have h := v.inputs
  simp only [signature, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

theorem Verified.effects (v : Verified x duty) : x.body.checkEffects = true := by
  have h := v.inputs
  simp only [signature, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem Verified.declared (v : Verified x duty) : x.body.result < x.body.types.length := by
  have h := v.inputs
  simp only [signature, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2 _ (List.mem_cons_self ..)

/-- Replay actual executions in the certificate. Determinism forces
each unguarded step to agree with the accepted step. -/
theorem Verified.replay (v : Verified x duty) (ran : At x pc s) :
    Arrives x.body (finishBlock x (examine x)) (beginState x) pc s := by
  induction ran with
  | entry => exact .entry
  | @follow i before block after j _ found step edge ih =>
    obtain ⟨_, _, hit, accepts⟩ := v.flow.progress ih
    cases hit.symm.trans found
    cases (executes_block accepts).symm.trans step
    exact .follow ih found accepts edge

theorem Verified.progress (v : Verified x duty) (ran : At x pc s) :
    ∃ block out, x.body.blocks[pc]? = some block ∧ finishBlock x (advance x) block s = some out := by
  obtain ⟨_, _, hit, ok⟩ := v.flow.progress (v.replay ran)
  exact ⟨_, _, hit, executes_block ok⟩

theorem Verified.accepts (v : Verified x duty) (ran : At x pc s)
    (found : x.body.blocks[pc]? = some blk)
    (done : finishBlock x (advance x) blk s = some t) :
    finishBlock x (examine x) blk s = some t := by
  obtain ⟨_, _, hit, ok⟩ := v.flow.progress (v.replay ran)
  cases hit.symm.trans found
  cases (executes_block ok).symm.trans done
  exact ok

theorem Verified.post (v : Verified x duty) (ran : At x pc s)
    (found : x.body.blocks[pc]? = some blk)
    (done : finishBlock x (advance x) blk s = some t) :
    discharge x duty blk.term t = true :=
  v.flow.checked (v.replay ran) found (v.accepts ran found done)

end Blood.Compiler.Ownership
