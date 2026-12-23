import Blood.Moves

/-! Safety for a finite control-flow graph. Edges can point backwards.
The only induction on runs is over finite prefixes of arbitrary length. -/
namespace Blood.Graph

/-- A label's instruction. Only structured exits require final obligations. -/
inductive Block (ι : Type) (n : Nat) where
  /-- Run an instruction before taking a single edge. -/
  | act (op : ι) (next : Fin n)
  /-- The environment may choose either continuation. -/
  | branch (yes no : Fin n)
  /-- Return or propagate a typed failure. -/
  | exit (reason : Moves.Exit)
  /-- Abort execution, skipping cleanup. -/
  | trap

/-- Edges can only name labels defined by the program. -/
abbrev Code (ι : Type) (n : Nat) := Fin n → Block ι n

/-- Partial operations signal invalid inputs with `none`. -/
abbrev Execute (ι σ : Type) := ι → σ → Option σ

/-- A proposed set of possible states at each label, before its instruction. -/
abbrev Certificate (α : Type) (n : Nat) := Fin n → List α

variable {n : Nat} {ι σ α : Type}

/-- Small-step execution does not consult a certificate. -/
inductive Edge (p : Code ι n) (exec : Execute ι σ) :
    Fin n → σ → Fin n → σ → Prop where
  /-- Invalid operations have no successor. -/
  | act {pc op next before after} :
      p pc = .act op next → exec op before = some after → Edge p exec pc before next after
  /-- Take the first branch. -/
  | yes {pc a b st} : p pc = .branch a b → Edge p exec pc st a st
  /-- Take the second branch. -/
  | no {pc a b st} : p pc = .branch a b → Edge p exec pc st b st

/-- Any number of steps from the given entry state. -/
inductive Reach (p : Code ι n) (exec : Execute ι σ) (entry : Fin n) (input : σ) :
    Fin n → σ → Prop where
  /-- Includes the starting configuration. -/
  | start : Reach p exec entry input entry input
  /-- Extend the path by one real step. -/
  | more {pc st next out} :
      Reach p exec entry input pc st → Edge p exec pc st next out →
      Reach p exec entry input next out

/-- A checked abstract state has a successor on every edge, or satisfies
the obligations of a structured exit. A trap is a defined terminal state. -/
def localCheck [DecidableEq α] (exec : Execute ι α) (ready : α → Bool)
    (cert : Certificate α n) (block : Block ι n) (st : α) : Bool :=
  match block with
  | .act op next =>
    match exec op st with
    | none => false
    | some out => decide (out ∈ cert next)
  | .branch a b => decide (st ∈ cert a ∧ st ∈ cert b)
  | .exit _ => ready st
  | .trap => true

/-- Check entry inclusion and closure under every possible step. The certificate
may overestimate reachability but can never hide a reachable error. -/
def validate [DecidableEq α] (p : Code ι n) (exec : Execute ι α) (ready : α → Bool)
    (cert : Certificate α n) (entry : Fin n) (input : α) : Bool :=
  decide (input ∈ cert entry) &&
    (List.finRange n).all fun pc => (cert pc).all (localCheck exec ready cert (p pc))

/-- Concrete execution either takes another step, exits cleanly or traps.
A stuck instruction satisfies none of these alternatives. -/
def Progress (p : Code ι n) (exec : Execute ι σ) (ready : σ → Bool) (pc : Fin n) (st : σ) : Prop :=
  (∃ next out, Edge p exec pc st next out) ∨
  (∃ reason, p pc = .exit reason ∧ ready st = true) ∨ p pc = .trap

/-- The simulation obligations connecting an abstract checker to the runtime. -/
structure Erasure (exec : Execute ι σ) (abs : Execute ι α)
    (ready : σ → Bool) (done : α → Bool) (forget : σ → α) : Prop where
  /-- Stuckness must be reflected as well as successful transitions. -/
  op : ∀ cmd st, abs cmd (forget st) = (exec cmd st).map forget
  /-- Both levels agree on exit obligations. -/
  exit : ∀ st, done (forget st) = ready st

variable [DecidableEq α] {p : Code ι n} {exec : Execute ι σ} {abs : Execute ι α}
  {ready : σ → Bool} {done : α → Bool} {forget : σ → α} {cert : Certificate α n}
  {entry pc : Fin n} {input st : σ}

private theorem checked_at (ok : validate p abs done cert entry (forget input) = true)
    (mem : forget st ∈ cert pc) :
    localCheck abs done cert (p pc) (forget st) = true := by
  simp only [validate, Bool.and_eq_true, List.all_eq_true] at ok
  exact ok.2 pc (List.mem_finRange _) _ mem

/-- Preservation includes back edges and joins with different incoming states. -/
theorem preservation (sim : Erasure exec abs ready done forget)
    (ok : validate p abs done cert entry (forget input) = true)
    (path : Reach p exec entry input pc st) : forget st ∈ cert pc := by
  induction path with
  | start =>
    simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1
  | more _ edge ih =>
    have good := checked_at ok ih
    cases edge with
    | act block ran => simpa [block, localCheck, sim.op, ran] using good
    | yes block =>
      simp [block, localCheck] at good
      exact good.1
    | no block =>
      simp [block, localCheck] at good
      exact good.2

/-- Validated graphs cannot reach a stuck instruction or an unclean return. -/
theorem progress (sim : Erasure exec abs ready done forget)
    (ok : validate p abs done cert entry (forget input) = true)
    (path : Reach p exec entry input pc st) : Progress p exec ready pc st := by
  have good := checked_at ok (preservation sim ok path)
  cases h : p pc with
  | act op next =>
    cases ran : exec op st with
    | none => simp [h, localCheck, sim.op, ran] at good
    | some out => exact .inl ⟨next, out, .act h ran⟩
  | branch a b => exact .inl ⟨a, st, .yes h⟩
  | exit tag => exact .inr (.inl ⟨tag, h, by simpa [h, localCheck, sim.exit] using good⟩)
  | trap => exact .inr (.inr h)

/-- Obtain the exit condition without having to eliminate non-exit alternatives. -/
theorem clean_exit (sim : Erasure exec abs ready done forget)
    (ok : validate p abs done cert entry (forget input) = true)
    (path : Reach p exec entry input pc st) {tag : Moves.Exit} (atExit : p pc = .exit tag) :
    ready st = true := by
  simpa [atExit, localCheck, sim.exit] using checked_at ok (preservation sim ok path)

end Blood.Graph
