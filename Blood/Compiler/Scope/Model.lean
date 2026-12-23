import Blood.Compiler.Machine
import Blood.Scalar

/-! A scoped worker can still run after cancellation. Until the matching
scope joins, its scalar captures must remain initialized and unchanged.
The parent monitor does not depend on which workers actually ran. -/
namespace Blood.Compiler.Scope

/-- Scalar slots of the parent. The frame and linear handles are tracked
by the protocol instead of as scalar values. -/
abbrev Values := Root → Option Blood.Scalar.U64

/-- A parent local dedicated to a task scope. -/
structure FrameId where
  /-- Local ordinal. -/
  index : Nat
deriving DecidableEq

/-- A linear task handle stored in a local. -/
structure Handle where
  /-- Local ordinal. -/
  index : Nat
deriving DecidableEq

/-- Checked code for a read-only worker. -/
structure Worker where
  /-- Borrowed parent locals in the order consumed by the body. -/
  captures : List Nat
  /-- Literal body with the captured locals as its formals. -/
  body : Body
  /-- Independent ownership and initialization proof. -/
  checked : Compiler.Verified body
  /-- The scalar machine covers all operations. -/
  scalar : body.scalarBody = true
  /-- Every capture is passed as a shared word and the result is unit. -/
  types : body.binders = List.replicate captures.length .view ∧
    body.types[body.result]? = some .unit ∧
    ∀ i, i < captures.length → body.typeOf (slot i) = some (.int false 64)

/-- A submitted job retains the location of its frame and its original
capture values as a specification of what the worker must observe. -/
structure Job where
  /-- Join point. -/
  frame : FrameId
  /-- Application handle. -/
  handle : Handle
  /-- Worker code and capture ordinals. -/
  worker : Worker
  /-- Ghost snapshot for reasoning about arbitrary schedules. -/
  original : Values

/-- Cancelling consumes the handle but leaves a join obligation. -/
inductive Child where
  /-- A handle must be consumed before leaving the scope. -/
  | running (job : Job)
  /-- The worker can still observe its captures. -/
  | cancelling (job : Job)

/-- Both phases lend the same locals. -/
def Child.job : Child → Job
  | .running j | .cancelling j => j

/-- A cancel request is legal exactly once on each live handle. -/
def Child.owns (h : Handle) : Child → Bool
  | .running j => j.handle == h
  | .cancelling _ => false

/-- Send a cancellation request to the matching worker only. -/
def Child.request (h : Handle) (c : Child) : Child :=
  if c.owns h then .cancelling c.job else c

@[simp] theorem Child.job_request (h : Handle) (c : Child) : (c.request h).job = c.job := by
  unfold request
  split <;> rfl

/-- Only children of this frame need to have relinquished their handles. -/
def Child.joinable (frame : FrameId) : Child → Bool
  | .running j => j.frame != frame
  | .cancelling _ => true

/-- Parent instructions after resolving the three task operations. -/
inductive Command where
  /-- Initialize a temporary. -/
  | literal (dst : Nat) (v : Blood.Scalar.U64)
  /-- Copy a scalar local into a temporary. -/
  | read (src dst : Nat)
  /-- Move a temporary into a parent local. -/
  | fill (src dst : Nat)
  /-- End local lifetimes. -/
  | clear (ids : List Nat)
  /-- Create a task scope. -/
  | enter (frame : FrameId)
  /-- Submit one worker and obtain its handle. -/
  | fork (frame : FrameId) (handle : Handle) (code : Worker)
  /-- Consume one handle without assuming the worker has stopped. -/
  | cancel (handle : Handle)
  /-- Wait for all children of one scope. -/
  | join (frame : FrameId)

/-- Parent state at any cut of the command sequence. -/
structure State where
  /-- Scalar slots, changed only by parent accesses. -/
  values : Values
  /-- Open frames, innermost first. -/
  frames : List FrameId
  /-- Workers whose scopes have not yet joined. -/
  children : List Child

/-- The closed parent has no arguments. -/
def initial : State := ⟨fun _ => none, [], []⟩

/-- Test conflicts against both running and cancelling jobs. -/
def State.free (s : State) (dest : Root) : Bool :=
  s.children.all fun c => c.job.worker.captures.all fun i => dest != .local i

/-- This check concerns only the interval between a fork and its join. -/
def State.assign (s : State) (dest : Root) (v : Blood.Scalar.U64) : Option State :=
  if s.free dest then
    some {s with values := fun r => if r = dest then some v else s.values r}
  else none

/-- Ending a local must leave every outstanding loan and scope intact. -/
def State.clear (s : State) (ids : List Nat) : Option State :=
  if ids.all (fun i => s.free (.local i) && !s.frames.contains ⟨i⟩ &&
      !s.children.any (Child.owns ⟨i⟩)) then
    some {s with values := fun r => match r with
      | .local i => if i ∈ ids then none else s.values r
      | .temp _ | .arena _ => s.values r}
  else none

/-- A fork snapshots the *specification* of the loan. Only the live
parent slots will be used when constructing a worker execution. -/
def step (command : Command) (s : State) : Option State :=
  match command with
  | .literal dst n => s.assign (.temp dst) n
  | .read src dst => (s.values (.local src)).bind (s.assign (.temp dst))
  | .fill src dst => do
    let value ← s.values (.temp src)
    let next ← s.assign (.local dst) value
    return {next with values := fun r => if r = .temp src then none else next.values r}
  | .clear ids => s.clear ids
  | .enter f =>
    if f ∈ s.frames then none
    else some {s with frames := f :: s.frames}
  | .fork f h w =>
    if s.frames.contains f && s.children.all (fun c => c.job.handle != h) &&
        w.captures.all (fun i => (s.values (.local i)).isSome) then
      some {s with children := .running ⟨f, h, w, s.values⟩ :: s.children}
    else none
  | .cancel h =>
    if s.children.any (Child.owns h) then
      some {s with children := s.children.map (Child.request h)}
    else none
  | .join f => do
    let head :: tail := s.frames | none
    if head == f && s.children.all (Child.joinable f) then
      some {s with frames := tail, children := s.children.filter (fun c => c.job.frame != f)}
    else none

/-- Execute a finite parent prefix. Workers can run between any two steps. -/
def run (commands : List Command) (s : State) : Option State :=
  commands.foldlM (fun st cmd => step cmd st) s

/-- A worker's captures still denote the very same initialized words. -/
def Job.Stable (job : Job) (current : Values) : Prop :=
  ∀ i ∈ job.worker.captures, ∃ v, current (.local i) = some v ∧ job.original (.local i) = some v

/-- A parent cut is safe for every worker, including cancelled ones. -/
def Safe (s : State) : Prop :=
  ∀ c ∈ s.children, c.job.Stable s.values ∧ c.job.frame ∈ s.frames

end Blood.Compiler.Scope
