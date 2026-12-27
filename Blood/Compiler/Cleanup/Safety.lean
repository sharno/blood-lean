import Blood.Compiler.Cleanup.Step

/-! Compare actual consumption to a source cleanup schedule on every
path. Conservation is independent of this check. The schedule adds order,
conditional cleanup and the distinction between masked and direct calls. -/
namespace Blood.Compiler.Cleanup

/-- A source registration, in order of evaluation. -/
inductive Registration where
  /-- A `defer` action runs on either kind of structured exit. -/
  | always (input : Nat)
  /-- An `errdefer` action runs only on a failure. -/
  | onError (input : Nat)
deriving DecidableEq

/-- Source-level contract for direct calls followed by pending actions. -/
structure Schedule where
  /-- Direct calls, in execution order. A replaced record field has its
  own identity even when an adjacent field survives the call. -/
  direct : List Place := []
  /-- Deferred actions, in registration order. -/
  deferred : List Registration := []
  /-- Resource transferred to the caller on successful completion. -/
  returned : Option Nat := none
deriving DecidableEq

/-- Actions expected on a particular path through cleanup. -/
def Registration.applies (exit : Moves.Exit) : Registration → Option Event
  | .always i => some ⟨slot i, .masked⟩
  | .onError i => match exit with
    | .success => none
    | .failure => some ⟨slot i, .masked⟩

/-- Source order for ordinary calls, then LIFO order for enabled cleanups. -/
def Schedule.events (s : Schedule) (exit : Moves.Exit) : List Event :=
  s.direct.map (fun p => ⟨p, .direct⟩) ++
    s.deferred.reverse.filterMap (Registration.applies exit)

/-- An owned result goes back to the caller only on success. -/
def Schedule.delivered (s : Schedule) : Moves.Exit → List Place
  | .success => s.returned.toList.map slot
  | .failure => []

/-- Every input is a whole linear record of the resolved type or a shared
scalar. The additional i32 registers only save and restore the mask depth. -/
def signature (d : ResourceProc) : Bool :=
  let b := d.decl.body
  d.fields == [.int false 64] && b.layoutOK && b.checkEffects &&
  b.types.all (fun ty => b.supports ty || ty == .int true 32) &&
  b.projections.isEmpty &&
  (b.result :: b.locals ++ b.temps).all (fun i => b.types[i]?.isSome) &&
  (List.range b.binders.length).all fun i =>
    match b.binders[i]? with
    | some .move => d.decl.typeAt (slot i) == some (.nominal d.record)
    | some .view => (b.typeOf (slot i)).any Ty.bits
    | none | some .mut => false

/-- The terminator determines the cleanup obligations. The schedule is
checked against the trace, never used by the operational semantics. -/
def post (b : Body) (spec : Schedule) (term : Term) (s : State) : Bool :=
  let check := fun exit t =>
    s.masks.isEmpty && s.history.reverse == spec.events exit &&
    b.restored s.store && b.accounted t s.store &&
    b.outputOK term (Store.erase s.store) &&
    deliveredIds b t s.store == spec.delivered exit
  match term with
  | .ret t => check .success t
  | .raise _ t => check .failure t
  | .branch .. | .jump _ | .trap => true
  | .unreachable => false

/-- Machine-checked evidence for a particular declaration and source schedule. -/
structure Verified (program : List ResourceProc) (d : ResourceProc) (spec : Schedule) where
  /-- Whole linear inputs and scalar borrows. -/
  inputs : signature d = true
  /-- Every block is executable and every reachable exit has been checked. -/
  flow : Flow d.decl.body (block program d) (initial d) (post d.decl.body spec)

/-- Attempt to certify the actual graph against the source schedule. -/
def verify (program : List ResourceProc) (d : ResourceProc) (spec : Schedule) (fuel : Nat) :
    Option (Verified program d spec) := do
  if h : signature d then
    let checked ← Flow.certify d.decl.body (block program d) (initial d) (post d.decl.body spec) fuel
    return ⟨h, checked⟩
  else none

/-- A structured transfer and the register carrying its payload. -/
inductive Sends : Term → Nat → Moves.Exit → Prop where
  /-- Return to the caller. -/
  | success (t : Nat) : Sends (.ret t) t .success
  /-- Leave via the specified failure row. -/
  | failure (row t : Nat) : Sends (.raise row t) t .failure

variable {program : List ResourceProc} {d : ResourceProc} {spec : Schedule}
  {pc t : Nat} {s out : State} {blk : Block} {exit : Moves.Exit}

/-- At each reachable block every owner is either still present or
already consumed once. This includes prefixes of infinite executions. -/
theorem prefix_once (well : signature d = true) (ran : At program d pc s) (p : Place) :
    s.ledger.count p = if p ∈ d.decl.body.owners then 1 else 0 := by
  have layout : d.decl.body.layoutOK = true := by
    simp only [signature, Bool.and_eq_true] at well
    exact well.1.1.1.1.1.2
  have apart := of_decide_eq_true (Bool.and_eq_true_iff.mp layout).1
  have distinct : d.decl.body.owners.Nodup :=
    (apart.filter _).imp fun rel => rel.1
  exact ((arrivals_ledger ran).count_eq p).symm.trans distinct.count

theorem Verified.progress (v : Verified program d spec) (ran : At program d pc s) :
    ∃ next after, d.decl.body.blocks[pc]? = some next ∧ block program d next s = some after :=
  v.flow.progress ran

/-- Each reachable instruction can execute and preserves the exact
accounting invariant. Even inside a cleanup block, no right disappears. -/
theorem Verified.instruction (v : Verified program d spec) (ran : At program d pc s)
    (found : d.decl.body.blocks[pc]? = some blk) {before after : List Op}
    {op : Op} {mid : State} (position : blk.ops = before ++ op :: after)
    (reached : run program d before s = some mid) :
    ∃ action next, decode program d op = some action ∧ step action mid = some next ∧
      ∀ p, next.ledger.count p = if p ∈ d.decl.body.owners then 1 else 0 := by
  obtain ⟨_, _, hit, done⟩ := v.progress ran
  cases hit.symm.trans found
  have ok := (Option.filter_eq_some_iff.mp done).1
  rw [position, run, List.foldlM_append] at ok
  obtain ⟨_, beforeEq, tail⟩ := Option.bind_eq_some_iff.mp ok
  cases beforeEq.symm.trans reached
  rw [List.foldlM_cons] at tail
  obtain ⟨next, did, _⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨action, decoded, stepped⟩ := Option.bind_eq_some_iff.mp did
  refine ⟨action, next, decoded, stepped, fun p => ?_⟩
  exact (((run_ledger reached).trans (step_ledger stepped)).count_eq p).symm.trans
    (prefix_once v.inputs ran p)

/-- At each real call, the source of the moved argument is a live
owner. A matching consumer in the same resolution environment runs with
no surviving ownership right. -/
theorem Verified.call (v : Verified program d spec) (ran : At program d pc s)
    (found : d.decl.body.blocks[pc]? = some blk) {before after : List Op}
    {dst : Nat} {call : Call} {mid : State} (position : blk.ops = before ++ .call dst call :: after)
    (reached : run program d before s = some mid) :
    ∃ callee ∈ program, d.decl.slots[call.target]? = some callee.decl.row ∧
      callee.record = d.record ∧
      (callee.decl.body.blocks.flatMap Block.ops).foldlM transfer (.owned (.local 0)) = some .spent ∧
      ∃ src token rest next, call.args = [.temp src] ∧
        Store.take (temp src) mid.store = some (.owner token, rest) ∧
        step (.consume dst src) mid = some next ∧ next.history = ⟨token, mid.mode⟩ :: mid.history := by
  obtain ⟨a, next, decoded, did, _⟩ := v.instruction ran found position reached
  simp only [decode] at decoded
  split at decoded <;> try contradiction
  rename_i src args
  split at decoded <;> try contradiction
  rename_i allowed
  cases decoded
  obtain ⟨callee, mem, target, nominal, body, _⟩ := destination allowed
  obtain ⟨_, _, _, _, consumedAll⟩ := consumed body
  obtain ⟨token, rest, took, recorded, _⟩ := records did
  exact ⟨callee, mem, target, nominal, consumedAll, src, token, rest, next, args, took, did, recorded⟩

/-- Mask restoration, exact cleanup trace, result and conservation on
every normal and failing exit. -/
structure Discharged (d : ResourceProc) (spec : Schedule) (out : State) (t : Nat)
    (exit : Moves.Exit) : Prop where
  /-- Return to the interrupt depth of the caller. -/
  restoredMask : out.masks = []
  /-- Actual execution order and mask context. -/
  ordered : out.history.reverse = spec.events exit
  /-- The caller receives its borrowed places intact. -/
  borrowed : d.decl.body.restored out.store = true
  /-- Ownership crosses the boundary according to the source result. -/
  result : deliveredIds d.decl.body t out.store = spec.delivered exit
  /-- A consumed input cannot also be returned or consumed a second time. -/
  once : ∀ p, (out.history.map Event.input ++ deliveredIds d.decl.body t out.store).count p =
    if p ∈ d.decl.body.owners then 1 else 0

theorem Verified.discharged (v : Verified program d spec) (ran : At program d pc s)
    (found : d.decl.body.blocks[pc]? = some blk) (done : block program d blk s = some out)
    (sent : Sends blk.term t exit) : Discharged d spec out t exit := by
  have ok := v.flow.checked ran found done
  have checked : out.masks = [] ∧ out.history.reverse = spec.events exit ∧
      d.decl.body.restored out.store = true ∧ d.decl.body.accounted t out.store = true ∧
      deliveredIds d.decl.body t out.store = spec.delivered exit := by
    generalize blk.term = term at sent ok
    cases sent <;> simp [post] at ok <;> exact ⟨ok.1.1.1.1.1, ok.1.1.1.1.2, ok.1.1.1.2,
      ok.1.1.2, ok.2⟩
  obtain ⟨masks, events, loans, accounted, result⟩ := checked
  refine ⟨masks, events, loans, result, ?_⟩
  intro p
  rw [delivered_inventory accounted]
  exact ((block_ledger done).count_eq p).symm.trans (prefix_once v.inputs ran p)

end Blood.Compiler.Cleanup
