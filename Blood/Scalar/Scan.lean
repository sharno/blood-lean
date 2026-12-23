import Blood.Scalar.Replay

/-! The checker replays the original ownership actions before inspecting
payloads. It can only certify a graph whose concrete machine never gets
stuck. Liveness on all paths is separate from this bounded translation. -/
namespace Blood.Scalar.Recover
open Blood.Compiler Blood.Compiler.Machine
open Blood.LLVM (Answer)

variable {k : ABI}

/-- Symbolic contents paired with the exact occupancy state of one path. -/
structure Facts (k : ABI) where
  /-- Concrete slot permissions and origins. -/
  tags : Store Compiler.Place
  /-- Source expression associated to each computed temporary. -/
  env : Env k

/-- Run the continuation after all the block's operations. Make every
possibly failing evaluation visible to the comparison. -/
def scan (mode : Mode) (done : Facts k → Option (Trace k)) :
    List Op → Facts k → Option (Trace k)
  | [], f => done f
  | op :: ops, f => do
    let tags ← execute op f.tags
    let a ← op.action
    let inst ← recover k mode a
    let u ← inst.val.replay f.env
    let tail ← scan mode done ops ⟨tags, u.after f.env⟩
    return u.before tail

/-- Execute the continuation only after normal completion of a block. -/
def conclude (post : Frame → Option Answer) (result : Option (Except Trap Frame)) :
    Option Answer := do
  match ← result with
  | .error t => project (.trapped t)
  | .ok out => post out

variable {c : Call k} {fs : Facts k} {m : Memory} {trace : Trace k}

theorem scan_correct {done : Facts k → Option (Trace k)} {post : Frame → Option Answer}
    (cont : ∀ (f : Facts k) (mem : Memory) (t : Trace k),
      Holds c f.env mem → done f = some t → post ⟨f.tags, mem⟩ = some (answer (t.eval c.mode c.args)))
    {ops : List Op} (ok : Holds c fs.env m) (got : scan c.mode done ops fs = some trace) :
    conclude post (instructions ops ⟨fs.tags, m⟩) = some (answer (trace.eval c.mode c.args)) := by
  induction ops generalizing fs m trace with
  | nil => exact cont fs m trace ok got
  | cons op ops ih =>
    rw [scan] at got
    obtain ⟨tags, ran, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨a, action, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨i, rfl⟩, _, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨u, replay, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨tail, rest, eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    have sim := replay_correct ok replay
    simp only [instructions, ran, action, Option.bind_eq_bind, Option.bind_some]
    cases outcome : (i.action c.mode).eval m with
    | error t =>
      rw [outcome] at sim
      exact sim tail
    | ok next =>
      rw [outcome] at sim
      rw [sim.2 tail]
      exact ih sim.1 rest

/-- A terminator is replayed only after the required value has been
initialized. Both arms of a branch must be recoverable. -/
def transfer (next : Nat → Facts k → Option (Trace k)) (term : Term)
    (f : Facts k) : Option (Trace k) :=
  if available term f.tags then
    match term with
    | .ret i => do return .ret (← f.env.word i)
    | .jump pc => next pc f
    | .branch i yes no => do
      let .greater a b ← f.env i | none
      return .branch a b (← next yes f) (← next no f)
    | .raise .. | .unreachable | .trap => none
  else none

/-- Explore the branch tree to the stated depth. Running out of fuel
rejects the translation, including when only one path needs more. -/
def walk (b : Body) (mode : Mode) : Nat → Nat → Facts k → Option (Trace k)
  | 0, _, _ => none
  | n + 1, pc, f => do
    let block ← b.blocks[pc]?
    scan mode (transfer (walk b mode n) block.term) block.ops f

/-- The continuation in the original machine at a terminator. -/
def dispatchThen (b : Body) (n : Nat) (term : Term) (f : Frame) : Option Answer :=
  if available term f.store then
    ((dispatch f term).bind (run b n)).bind project
  else none

private theorem resume {b : Body} {pc : Nat} {block : Block} (found : b.blocks[pc]? = some block)
    (n : Nat) (f : Frame) :
    (run b (n + 1) (.live pc f)).bind project =
      conclude (dispatchThen b n block.term) (instructions block.ops f) := by
  simp only [run, step, found, Option.bind_eq_bind, Option.bind_some]
  cases h : instructions block.ops f with
  | none => rfl
  | some out =>
    cases out with
    | error t => cases n <;> rfl
    | ok v => cases h : available block.term v.store <;>
      simp [h, conclude, dispatchThen]

theorem walk_correct {b : Body} {n pc : Nat}
    (ok : Holds c fs.env m) (got : walk b c.mode n pc fs = some trace) :
    (run b n (.live pc ⟨fs.tags, m⟩)).bind project = some (answer (trace.eval c.mode c.args)) := by
  induction n generalizing pc fs m trace with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at got
    obtain ⟨bl, found, scanOK⟩ := Option.bind_eq_some_iff.mp got
    rw [resume found]
    refine scan_correct ?_ ok scanOK
    intro f mem t holds recovered
    unfold transfer at recovered
    split at recovered
    case isFalse => contradiction
    rename_i ready
    simp only [dispatchThen, ready, ↓reduceIte]
    generalize bl.term = term at recovered ⊢
    cases term with
    | jump j => exact ih holds recovered
    | trap | unreachable | raise => contradiction
    | ret i =>
      obtain ⟨e, read, eq⟩ := Option.bind_eq_some_iff.mp recovered
      cases eq
      obtain ⟨x, val, repr⟩ := holds.word read
      simp only [Trace.eval, val, dispatch, Option.bind_some, repr]
      cases n <;> rfl
    | branch i yes no =>
      obtain ⟨v, lookup, next⟩ := Option.bind_eq_some_iff.mp recovered
      cases v with
      | word => contradiction
      | greater a d =>
        obtain ⟨l, left, rest⟩ := Option.bind_eq_some_iff.mp next
        obtain ⟨r, right, eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        obtain ⟨x, y, hx, hy, test⟩ := holds.regs i _ lookup
        simp only [Trace.eval, hx, hy, ok_bind, dispatch, test, decide_eq_true_eq]
        by_cases h : x.val > y.val <;> simp only [h, ↓reduceIte]
        · exact ih holds left
        · exact ih holds right

/-- A missing path, operand or guard, or a different order of observable
operations, cannot pass as a successful comparison. -/
def check (source : Definition) (b : Body) (fuel : Nat) : Bool :=
  decide (walk b source.mode fuel b.entry ⟨b.start id, fun _ => none⟩ = some source.body.trace)

/-- Translation validation for arbitrary accepted scalar graphs. No concrete
test inputs or separate progress assumptions occur in the hypothesis. -/
theorem correct {source : Definition} {b : Body} {fuel : Nat}
    (accepted : check source b fuel = true) (args : Inputs source.abi) (outside : Nat) :
    (run b fuel (start b (memory source.abi args outside))).bind project =
      some (answer (source.call args)) := by
  let c : Call source.abi := ⟨source.mode, args, outside⟩
  have h := walk_correct (b := b) (n := fuel) (pc := b.entry) (trace := source.body.trace)
    (fs := ⟨b.start id, fun _ => none⟩) (initial_holds c) (of_decide_eq_true accepted)
  rw [Expr.trace_correct] at h
  exact h

end Blood.Scalar.Recover
