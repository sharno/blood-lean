import Blood.Compiler.Infer.Unify.Limits

/-! Composing calls in one type table. The caller may keep a mark
open across many calls and continue after any rejection. -/
namespace Blood.Compiler.Infer.Unify
open Occurs (State)

/-- Exactly the entry conditions of the checked unifier. -/
structure Input (nodes : List Ty) (s : State) : Prop extends Sound nodes s where
  /-- Resolver, occurs and undo budgets. -/
  limits : Limits nodes s.arena
  /-- No stale writes outside a transaction. -/
  clean : s.arena.table.Clean
  /-- Opening the child mark fits the mark stack. -/
  mark : s.arena.table.marks.length + 1 < 2^64

/-- One step preserves the conditions for a later call, with enough
journal information for an outer rollback. -/
structure StepResult (s : State) (g : Goal) (out : Response) : Prop extends Outcome s g out where
  /-- The same table supports the next equation. -/
  next : Input g.nodes out.2
  /-- No allocation or mutation of immutable columns. -/
  edits : Arena.Edits s.arena out.2.arena (2 * s.arena.table.rows.slots.countP unassigned)

variable {g : Goal} {s : State} {n : Nat} {out : Response}

theorem Input.result (input : Input g.nodes s) (ran : transaction (solve n) s g = some out) :
    StepResult s g out := by
  have post := transaction_correct input.toSound ran
  have edits : Arena.Edits s.arena out.2.arena (2 * s.arena.table.rows.slots.countP unassigned) := by
    obtain ⟨answer, next⟩ := out
    cases answer with
    | error e =>
      rw [post.error e rfl]
      exact .refl _ _
    | ok u =>
      obtain ⟨changes, names, sites⟩ := committed input.clean (journaled n s g) ran
      obtain ⟨_, same, _⟩ := post.extendsArena
      exact ⟨names, sites, same.count, changes, Nat.le_trans (Nat.le_add_right _ _) post.trail⟩
  exact ⟨post, ⟨post.sound, input.limits.next post, edits.changes.clean input.clean,
    by rw [edits.changes.marks]; exact input.mark⟩, edits⟩

/-- A caller can submit different pairs and policies against the same
body and signature environment. -/
structure Equation where
  /-- Expected and supplied type IDs. -/
  pair : Pair
  /-- Read, write or exact comparison. -/
  rel : Types.Rel
deriving DecidableEq

/-- Reconstruct the public arguments for a single call. -/
def Equation.goal (nodes : List Ty) (sigs : Signatures) (e : Equation) : Goal :=
  ⟨nodes, sigs, e.pair.left, e.pair.right, e.rel⟩

/-- Observable result of each call, with the input stored alongside its answer. -/
abbrev Report := Equation × Except UnifyErr Unit

/-- Continue on both success and rejection. The outer option is
reserved for programs that fail to execute. -/
def sequence (call : State → Goal → Option Response) (nodes : List Ty) (sigs : Signatures) :
    List Equation → State → Option (List Report × State)
  | [], s => some ([], s)
  | e :: es, s => do
    let (answer, next) ← call s (e.goal nodes sigs)
    let (reports, post) ← sequence call nodes sigs es next
    return ((e, answer) :: reports, post)

/-- Requirements on the caller-supplied program, discharged for the
parsed implementation by its transaction theorem. -/
def Executes (call : State → Goal → Option Response) : Prop :=
  ∀ {g : Goal} {s : State}, Input g.nodes s →
    ∃ out, call s g = some out ∧ StepResult s g out

/-- The bound on the whole list depends only on the initial state.
Even an unbounded number of successful comparisons cannot log more. -/
structure Results (nodes : List Ty) (sigs : Signatures) (s : State) (requests : List Equation)
    (reports : List Report) (post : State) : Prop where
  /-- The answers are in request order with no omissions. -/
  order : reports.map Prod.fst = requests
  /-- Further calls remain legal. -/
  input : Input nodes post
  /-- Every old solution survives. -/
  extendsArena : Extends s.arena post.arena
  /-- Every success holds simultaneously, including across failed calls. -/
  solved : ∀ e, (e, .ok ()) ∈ reports → (e.goal nodes sigs).holds post.arena
  /-- A single undo budget for the whole sequence. -/
  trail : trailBound post.arena ≤ trailBound s.arena
  /-- One outer rollback can undo the sequence. -/
  edits : Arena.Edits s.arena post.arena (2 * s.arena.table.rows.slots.countP unassigned)

theorem Executes.sequence_total {call : State → Goal → Option Response} {nodes : List Ty}
    (available : Executes call) (input : Input nodes s) (sigs : Signatures) (es : List Equation) :
    ∃ reports post, sequence call nodes sigs es s = some (reports, post) ∧
      Results nodes sigs s es reports post := by
  induction es generalizing s with
  | nil =>
    exact ⟨[], s, rfl, rfl, input, .refl _, by simp, Nat.le_refl _, .refl _ _⟩
  | cons e es ih =>
    obtain ⟨⟨answer, next⟩, first, one⟩ := available (g := e.goal nodes sigs) input
    obtain ⟨reports, post, rest, many⟩ := ih one.next
    have trail := Nat.le_trans many.trail one.trail
    have edits := one.edits.trans many.edits
    refine ⟨(e, answer) :: reports, post, ?_, ?_, many.input, one.extendsArena.trans many.extendsArena,
      ?_, trail, ⟨edits.tys, edits.origins, edits.count, edits.changes,
        Nat.le_trans (Nat.le_add_right _ _) trail⟩⟩
    · simp [sequence, first, rest]
    · simp [many.order]
    · intro other yes
      rcases List.mem_cons.mp yes with eq | later
      · cases eq
        exact Fits.later (one.success rfl) many.extendsArena one.next.ready many.input.ready
      · exact many.solved other later

end Blood.Compiler.Infer.Unify
