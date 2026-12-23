import Blood.Compiler.Own.Numbers.Consistent

namespace Blood.Compiler.Own.Numbers
open Vacancies (Slot ValueId)

/-- A runtime access to a place by its original id. The two independent
executions compared below need only share their input parameters. -/
structure Access (g : Context) (args : Inputs) (p : Nat) (place : Place) (read : Indices) :
    Prop where
  /-- Projection in the original graph. -/
  bound : ∃ b, g.places[p]? = some b ∧ b.place = place
  /-- A state in which the designated index registers have their observed values. -/
  state : ∃ s, Write.Reachable g.definitions args s ∧ Reads s read place.steps

variable {e : Export} {input : Input} {m : List ValueId} {c : Certificate} {s : Slot}
  {args : Inputs} {p q : Nat} {a b : Place} {l r : Indices}

/-- Matching slots have exactly the same concrete projection sequence. This
also applies to two different index temporaries computed on different paths.
It compares logical locations with fixed roots, without identifying the
addresses stored behind arbitrary dereferences. -/
theorem same_location (ok : e.Checked) (valid : c.accepts ⟨input, e.bindings⟩ m = true)
    (left : Vacancies.Program.lookup e.bindings e.mapping m p = some s)
    (right : Vacancies.Program.lookup e.bindings e.mapping m q = some s)
    (useL : Access ⟨input, e.bindings⟩ args p a l)
    (useR : Access ⟨input, e.bindings⟩ args q b r) :
    a.root = b.root ∧ a.steps.map (Step.denote l) = b.steps.map (Step.denote r) := by
  obtain ⟨⟨x, hx, rfl⟩, regs, runX, readsX⟩ := useL
  obtain ⟨⟨y, hy, rfl⟩, other, runY, readsY⟩ := useR
  exact Vacancies.same_location ok hx hy left right
    (Certificate.consistent valid (List.mem_of_getElem? hx) runX readsX (fun _ => 0))
    (Certificate.consistent valid (List.mem_of_getElem? hy) runY readsY (fun _ => 0))

end Blood.Compiler.Own.Numbers
