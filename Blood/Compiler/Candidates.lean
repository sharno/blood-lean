import Blood.Compiler.Resources

/-! The certificate records all reachable lender alternatives, including
ones that a source-level function summary merges into a larger path.
Use these candidates when composing direct calls. -/
namespace Blood.Compiler

/-- One possible root or component of the returned value. -/
structure Borrow where
  /-- The component in the result. -/
  output : List (Step Unit)
  /-- The source in the callee. -/
  lender : Lender
deriving DecidableEq

/-- The possible loans in a single post-state. -/
def returnedLoans (term : Term) (s : Store Unit) : List Borrow :=
  match term with
  | .ret t =>
    match Store.fetch (temp t) s with
    | some (.loan lender) => [⟨[], lender⟩]
    | some (.package shape fields) =>
      fields.zipIdx.map fun (l, i) => ⟨shape.output i, l⟩
    | none | some .hole | some .bits | some (.owner _) => []
  | .jump _ | .branch .. | .raise .. | .trap | .unreachable => []

variable {b : Body} {α : Type} {labels : Place → α} {i t : Nat} {block : Block}
  {st out : Store α} {l : Lender}

/-- Extract loans from the verified post-state set, without consulting the
caller's or callee's declared result origins. -/
def Verified.candidates (v : Verified b) : List Borrow :=
  (List.finRange v.graph.size).flatMap fun ix =>
    (v.cert (v.graph.last ix)).flatMap (returnedLoans (b.blocks.get ix).term)

/-- The extraction covers every concrete return that can reach the graph. -/
theorem Verified.candidate (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st)
    (found : b.blocks[i]? = some block) (step : runBlock block st = some out)
    {loan : Borrow} (got : loan ∈ returnedLoans block.term (Store.erase out)) :
    loan ∈ v.candidates := by
  obtain ⟨ix, rfl, member⟩ := v.post_mem ran found step
  exact List.mem_flatMap.mpr ⟨ix, List.mem_finRange ix,
    List.mem_flatMap.mpr ⟨_, member, got⟩⟩

theorem Verified.root_candidate (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st)
    (found : b.blocks[i]? = some block) (step : runBlock block st = some out)
    (returned : block.term = .ret t) (got : Store.fetch (temp t) out = some (.loan l)) :
    Borrow.mk [] l ∈ v.candidates := by
  apply v.candidate ran found step
  simp [returnedLoans, returned, fetch_erase, got, Cell.erase]

theorem Verified.part_candidate (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st)
    (found : b.blocks[i]? = some block) (step : runBlock block st = some out)
    (returned : block.term = .ret t) {shape : Shape} {fields : List Lender}
    (got : Store.fetch (temp t) out = some (.package shape fields))
    {idx : Nat} (member : fields[idx]? = some l) :
    Borrow.mk (shape.output idx) l ∈ v.candidates := by
  apply v.candidate ran found step
  simp only [returnedLoans, returned, fetch_erase, got, Option.map_some, Cell.erase]
  exact List.mem_map.mpr ⟨(l, idx), List.mem_zipIdx_iff_getElem?.mpr member, rfl⟩

/-- Every candidate passed the callee's result-origin checks. -/
theorem Verified.reports_candidate (v : Verified b)
    {loan : Borrow} (member : loan ∈ v.candidates) :
    ReportsAt b loan.output loan.lender := by
  obtain ⟨ix, _, atExit⟩ := List.mem_flatMap.mp member
  obtain ⟨s, post, included⟩ := List.mem_flatMap.mp atExit
  have checked := v.outputs
  simp only [Routed.checkOutputs, List.all_eq_true] at checked
  have ok := (Bool.and_eq_true_iff.mp (checked ix (List.mem_finRange ix) s post)).1
  change b.outputOK (b.blocks.get ix).term s = true at ok
  unfold returnedLoans at included
  split at included
  all_goals try contradiction
  rename_i t ret
  simp only [Body.outputOK, Body.outputWith, ret] at ok
  split at included
  · rename_i l val
    simp only [List.mem_singleton] at included
    subst loan
    cases ty : b.types[b.result]? with
    | none => simp [ty, val] at ok
    | some t =>
      cases t <;> simp [ty, val, Body.loanOK] at ok
      exact reports_of_check ok.1
  · rename_i shape parts val
    obtain ⟨⟨l, idx⟩, atPart, rfl⟩ := List.mem_map.mp included
    cases ty : b.types[b.result]? with
    | none => simp [ty, val] at ok
    | some t =>
      simp only [ty, val, Bool.and_eq_true, List.all_eq_true] at ok
      exact reports_of_check (Bool.and_eq_true_iff.mp (ok.2 _ atPart)).1
  all_goals contradiction

end Blood.Compiler
