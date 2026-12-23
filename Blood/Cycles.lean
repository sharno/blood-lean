import Blood.Graph
import Blood.BorrowedMoves

namespace Blood.Graph

variable {n : Nat} {ι α : Type}

/-- An edge to explore. The queue is only a way to propose invariants.
It does not participate in checking their correctness. -/
abbrev Point (α : Type) (n : Nat) := Fin n × α

private def successors (exec : Execute ι α) (st : α) : Block ι n → List (Point α n)
  | .act cmd next => ((exec cmd st).map (next, ·)).toList
  | .branch a b => [(a, st), (b, st)]
  | .exit _ | .trap => []

private def visit [DecidableEq α] (p : Code ι n) (exec : Execute ι α)
    (seen : List (Point α n)) : Nat → List (Point α n) → Option (List (Point α n))
  | _, [] => some seen
  | 0, _ :: _ => none
  | fuel + 1, pt :: work =>
    if pt ∈ seen then visit p exec seen fuel work
    else visit p exec (pt :: seen) fuel (successors exec pt.2 (p pt.1) ++ work)

/-- Exhaustion produces no candidate. Reaching a fixed point is insufficient
for acceptance since a failed operation has no successor to enqueue. -/
def infer [DecidableEq α] (p : Code ι n) (exec : Execute ι α)
    (entry : Fin n) (input : α) (fuel : Nat) : Option (Certificate α n) :=
  (visit p exec [] fuel [(entry, input)]).map fun reached pc =>
    reached.filterMap fun pt => if pt.1 = pc then some pt.2 else none

/-- A checked certificate carries its validation proof, even when computed. -/
def certify [DecidableEq α] (p : Code ι n) (exec : Execute ι α) (ready : α → Bool)
    (entry : Fin n) (input : α) (fuel : Nat) :
    Option { c : Certificate α n // validate p exec ready c entry input = true } := do
  let candidate ← infer p exec entry input fuel
  if h : validate p exec ready candidate entry input = true then
    some ⟨candidate, h⟩
  else none

end Blood.Graph

namespace Blood.Moves
open Graph

variable {α : Type} {n : Nat} {p : Code Op n} {entry pc : Fin n} {input st : Frame α}
  {cert : Certificate (Frame Unit) n}

/-- Forgetting labels is an exact simulation of ownership operations. -/
theorem erasure : Erasure (step (α := α)) step Frame.ready Frame.ready Frame.erase :=
  ⟨step_erase, Frame.ready_erase⟩

/-- No finite number of loop iterations can duplicate, lose or reclaim a token. -/
theorem reach_preserves (run : Reach p step entry input pc st) : Preserves input st := by
  induction run with
  | start => exact .refl _
  | more _ edge ih =>
    cases edge with
    | act _ ran => exact ih.trans (step_preserves ran)
    | yes | no => exact ih

/-- A reachable instruction of a checked cyclic graph cannot get stuck.
Nothing in the theorem bounds the length of the execution prefix. -/
theorem cycles_safe (ok : Graph.validate p step Frame.ready cert entry input.erase = true)
    (run : Reach p step entry input pc st) :
    Progress p step Frame.ready pc st ∧ Preserves input st :=
  ⟨progress erasure ok run, reach_preserves run⟩

/-- Returning or failing after any number of back edges leaves exactly one
copy of each starting resource in the caller record or consumption log. -/
theorem cycles_linear [DecidableEq α] (ok : Graph.validate p step Frame.ready cert entry input.erase = true)
    (unique : input.inventory.Nodup) (run : Reach p step entry input pc st)
    {tag : Exit} (returned : p pc = .exit tag) :
    st.root.full = true ∧ st.held = [] ∧ st.root.shape = input.root.shape ∧
      ∀ id, (st.root.ids ++ st.spent).count id = if id ∈ input.inventory then 1 else 0 := by
  exact (reach_preserves run).account unique (clean_exit erasure ok run returned)

end Blood.Moves
