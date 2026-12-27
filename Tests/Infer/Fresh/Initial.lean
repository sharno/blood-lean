import Blood.Compiler.Infer.Fresh.Initial
import Tests.Infer.Unify.Sequence

namespace Blood.Compiler.Infer.Tests.Checked
open Unify
open Occurs (State)

/-- The parsed constructor initializes the journal and rank columns.
The other projected columns use the empty defaults of InferTable. -/
def newTable : Option State :=
  create.map fun table => ⟨⟨table, [], []⟩, .empty⟩

theorem new_eq : newTable = some Fresh.initial := by
  rw [newTable, create_eq]
  rfl

/-- Start from the checked empty table and solve the requested list
without assuming any valid initial inference state. -/
theorem from_empty (sigs : Signatures) (es : List Equation) :
    ∃ s reports post, newTable = some s ∧ Fresh.Valid [] s ∧
      Unify.sequence call [] sigs es s = some (reports, post) ∧
      Results [] sigs s es reports post := by
  obtain ⟨reports, post, ran, ok⟩ := available.sequence_total Fresh.empty.toInput sigs es
  exact ⟨_, reports, post, new_eq, Fresh.empty, ran, ok⟩

/-- All preconditions for a mixed sequence on a concrete table are
supplied by the constructor, the body and its size bounds. -/
theorem from_concrete {nodes : List Ty} {level : Nat → Nat} (sigs : Signatures) (es : List Equation)
    (concrete : ∀ t ∈ nodes, variableOf t = none)
    (order : checksOrder nodes Fresh.initial.arena level = true)
    (hops : nodes.length < 2^64) (queue : 1 + Occurs.edges nodes < 2^64) :
    ∃ s reports post, newTable = some s ∧ Fresh.Valid nodes s ∧
      Unify.sequence call nodes sigs es s = some (reports, post) ∧
      Results nodes sigs s es reports post := by
  have good := Fresh.start concrete order hops queue
  obtain ⟨reports, post, ran, ok⟩ := available.sequence_total good.toInput sigs es
  exact ⟨_, reports, post, new_eq, good, ran, ok⟩

end Blood.Compiler.Infer.Tests.Checked
