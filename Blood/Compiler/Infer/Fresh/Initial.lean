import Blood.Compiler.Infer.Unify.Sequence
import Blood.Compiler.Infer.Unify.Order

namespace Blood.Compiler.Infer.Fresh
open Occurs (State)
open Unify (Input StepResult)

/-- Columns initialized by the default fields of the inference table.
The occurrence scratch is empty and no canonical names have been minted. -/
def initial : State := ⟨⟨Table.empty, [], []⟩, .empty⟩

/-- Allocating a variable appends to both immutable columns.
This stronger invariant matters when allocating another variable. -/
structure Aligned (a : Arena) : Prop where
  /-- Canonical IDs are stored in the order of allocation. -/
  names : a.tys.length = a.table.rows.slots.length
  /-- The immutable provenance column uses the same indices. -/
  origins : a.origins.length = a.table.rows.slots.length

/-- An inference table on which the checker can make another call or
append a new variable, subject to the additional space for that row. -/
structure Valid (nodes : List Ty) (s : State) : Prop extends Input nodes s where
  /-- No dangling names or origins beyond the variable table. -/
  aligned : Aligned s.arena

variable {g : Unify.Goal} {s : State} {out : Response}

theorem Aligned.after {a b : Arena} {n : Nat} (ok : Aligned a) (edits : a.Edits b n) : Aligned b :=
  ⟨by rw [edits.tys, edits.count, ok.names], by rw [edits.origins, edits.count, ok.origins]⟩

theorem Valid.after (ok : Valid g.nodes s) (step : StepResult s g out) : Valid g.nodes out.2 :=
  ⟨step.next, ok.aligned.after step.edits⟩

theorem Valid.after_many {nodes : List Ty} {sigs : Unify.Signatures} {post : State}
    {es : List Unify.Equation} {rs : List Unify.Report} (ok : Valid nodes s)
    (many : Unify.Results nodes sigs s es rs post) : Valid nodes post :=
  ⟨many.input, ok.aligned.after many.edits⟩

/-- A fresh inference table can accompany an existing type table if
it contains no inference variables and its child graph is acyclic. -/
theorem start {nodes : List Ty} {level : Nat → Nat}
    (concrete : ∀ t ∈ nodes, variableOf t = none)
    (order : Unify.checksOrder nodes initial.arena level = true)
    (hops : nodes.length < 2^64) (queue : 1 + Occurs.edges nodes < 2^64) :
    Valid nodes initial := by
  have ready : Ready nodes initial.arena := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Forest, initial, Table.empty]
    · intro i v hit
      have no := concrete _ (List.mem_of_getElem? hit)
      contradiction
    · simp [initial, Table.empty]
    · simp [initial, Table.empty]
  have ranked : Ranked initial.arena := by
    refine ⟨rfl, by decide, ?_⟩
    intro v k root
    have := root.valid
    simp [initial, Table.empty] at this
  exact ⟨⟨⟨ready, ranked, by simp [initial, Occurs.Scratch.empty, Occurs.Scratch.Valid],
    Unify.ordered order⟩, ⟨⟨hops, queue⟩, by decide⟩, fun _ => rfl, by decide⟩, rfl, rfl⟩

theorem empty : Valid [] initial :=
  start (level := id) (by simp) rfl (by decide) (by decide)

end Blood.Compiler.Infer.Fresh
