import Blood.Compiler.Check

namespace Blood.Compiler

variable {α : Type} {b : Body} {st out : Store α} {labels : Place → α}
  {i t : Nat} {block : Block}

@[simp] theorem start_erase (b : Body) (labels : Place → α) :
    Store.erase (b.start labels) = b.input := by
  simp [Body.input, Body.start, Store.erase, Function.comp_def, Cell.erase]
  intro p _
  unfold Body.initialCell
  cases b.typeOf p with
  | none => rfl
  | some ty => cases ty <;> rfl

@[simp] theorem restored_erase (b : Body) (s : Store α) :
    b.restored (Store.erase s) = b.restored s := by
  simp only [Body.restored, lookup_erase, Option.map_map]
  have eq (v : Cell α) : v.erase.erase = v.erase := by cases v <;> rfl
  have comp : Cell.erase ∘ (Cell.erase (α := α)) = Cell.erase := funext eq
  rw [comp]

@[simp] theorem accounted_erase (b : Body) (s : Store α) (t : Nat) :
    b.accounted t (Store.erase s) = b.accounted t s := by
  simp [Body.accounted, Store.erase, Function.comp_def, List.all_map]

/-- A block runs on runtime owners exactly when it runs on their abstract
slots, and the two evaluations agree about outstanding exit obligations. -/
theorem erasure (b : Body) :
    Graph.Erasure (runBlock (α := α)) runBlock b.restored b.restored Store.erase :=
  ⟨runBlock_erase, restored_erase b⟩

/-- The executable origin test implies the logical relation to actual storage. -/
theorem source_covers {claim : Source} {lender : Lender}
    (ok : claim.matchesLoan lender = true) : claim.covers lender := of_decide_eq_true ok

/-- A runtime lender is either present in restored caller storage or a
borrow forwarded from an input handle. No callee temporary qualifies. -/
inductive Survives (b : Body) (s : Store α) : Lender → Prop where
  /-- A direct borrow still has a readable place. -/
  | storage {p v} : p ∈ b.retained → Store.fetch p s = some v → Survives b s (.storage p)
  /-- The input itself supplied this handle. -/
  | held {p} : p ∈ b.parameters → b.input.lookup p = some (.loan (.held p)) → Survives b s (.held p)

theorem survives_of_check {l : Lender} (h : b.survives (Store.erase st) l = true) :
    Survives b st l := by
  cases l with
  | storage p =>
    simp [Body.survives, fetch_erase, Option.isSome_iff_exists] at h
    obtain ⟨mem, _, got⟩ := h
    exact .storage mem got
  | held p =>
    simp [Body.survives] at h
    exact .held h.1 h.2

/-- The indicated slot of the compiler's successful result includes
a shared origin covering the actual loan. -/
def ReportsAt (b : Body) (path : List (Step Unit)) (l : Lender) : Prop :=
  ∃ rows, b.origins[0]? = some rows ∧ ∃ row ∈ rows,
    row.output = path ∧ row.kind = .view ∧ ∃ src ∈ row.sources, src.covers l

/-- Origin of a view that is itself the entire result. -/
abbrev Reports (b : Body) := ReportsAt b []

theorem reports_of_check {l : Lender} {path : List (Step Unit)}
    (h : b.listedAt path l = true) : ReportsAt b path l := by
  simp only [Body.listedAt, Option.any_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  obtain ⟨rows, found, row, mem, ⟨root, shared⟩, claim, listed, covered⟩ := h
  exact ⟨rows, found, row, mem, root, shared, claim, listed, source_covers covered⟩

/-- A declared view result must be an actual loan that passed the
given test, independently of how the flow certificate was built. -/
theorem output_view {check : List (Step Unit) → Lender → Bool}
    (checked : b.outputWith check (.ret t) (Store.erase out) = true)
    {elem : Nat} (result : b.types[b.result]? = some (.view elem)) :
    ∃ l, Store.fetch (temp t) out = some (.loan l) ∧ check [] l = true := by
  simp only [Body.outputWith, result, fetch_erase] at checked
  cases hit : Store.fetch (temp t) out with
  | none => simp [hit] at checked
  | some value =>
    cases value with
    | hole | owner | bits => simp [hit, Cell.erase, Ty.bits, Ty.resource] at checked
    | «package» shape _ => cases shape <;> simp [hit, Cell.erase, Shape.fits] at checked
    | loan l =>
      simp [hit, Cell.erase] at checked
      exact ⟨l, rfl, checked⟩

/-- Each actual component passed the test at its own output path. -/
theorem output_component {check : List (Step Unit) → Lender → Bool}
    (checked : b.outputWith check (.ret t) (Store.erase out) = true)
    {shape : Shape} {sources : List Lender}
    (packed : Store.fetch (temp t) out = some (.package shape sources))
    {index : Nat} {lender : Lender} (atIndex : sources[index]? = some lender) :
    check (shape.output index) lender = true := by
  simp only [Body.outputWith, fetch_erase, packed, Option.map_some, Cell.erase] at checked
  have hit : sources.zipIdx[index]? = some (lender, index) := by
    simp [List.getElem?_zipIdx, atIndex]
  cases hty : b.types[b.result]? with
  | none => simp [hty] at checked
  | some ty =>
    simp only [hty, Bool.and_eq_true, List.all_eq_true] at checked
    exact checked.2 _ (List.mem_of_getElem? hit)

namespace Verified

/-- Use the checked raw ordinals for this certificate. -/
def graph (v : Verified b) : Routed := ⟨b, v.routed⟩

private theorem validated (v : Verified b) (labels : Place → α) :
    Graph.validate v.graph.code runBlock b.restored v.cert (v.graph.first v.graph.entry)
      (Store.erase (b.start labels)) = true := by
  rw [start_erase]
  exact v.closed

/-- A reachable raw block cannot fail on a missing value, move from a hole,
overwrite an owner or use a revoked loan. Branches may go around a loop any
number of times. The resource identities need not be known to the checker. -/
theorem progress (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st) :
    ∃ blk next, b.blocks[i]? = some blk ∧ runBlock blk st = some next :=
  Routed.progress (p := v.graph) (erasure b) (v.validated labels) ran

/-- Decompose a successful block at any instruction boundary. In particular
the result covers temporary holes inside a block as well as at CFG labels. -/
theorem instruction (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st)
    (found : b.blocks[i]? = some block) {pre post : List Op} {op : Op}
    (atOp : block.ops = pre ++ op :: post) :
    ∃ mid next, sequence pre st = some mid ∧ execute op mid = some next := by
  obtain ⟨blk, next, link, ranBlock⟩ := v.progress ran
  have eq := Option.some.inj (link.symm.trans found)
  subst blk
  have seq := (Option.filter_eq_some_iff.mp ranBlock).1
  simp only [atOp, sequence, List.foldlM_append, List.foldlM_cons] at seq
  obtain ⟨mid, before, rest⟩ := Option.bind_eq_some_iff.mp seq
  obtain ⟨after, step, _⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨mid, after, before, step⟩

/-- Every normal return restores the borrowed parameters. -/
theorem clean (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st)
    (found : b.blocks[i]? = some block) (step : runBlock block st = some out)
    (returned : block.term = .ret t) :
    b.restored out = true :=
  Routed.clean (p := v.graph) (erasure b) (v.validated labels) ran found step (.inl ⟨t, returned⟩)

/-- A raised error cannot bypass restoration of a borrowed slot. -/
theorem clean_raise (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st)
    (found : b.blocks[i]? = some block) (step : runBlock block st = some out)
    {row : Nat} (raised : block.term = .raise row t) : b.restored out = true :=
  Routed.clean (p := v.graph) (erasure b) (v.validated labels) ran found step
    (.inr ⟨row, t, raised⟩)

theorem post_mem (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st)
    (found : b.blocks[i]? = some block) (step : runBlock block st = some out) :
    ∃ ix : Fin v.graph.size, b.blocks.get ix = block ∧
      Store.erase out ∈ v.cert (v.graph.last ix) := by
  obtain ⟨ix, rfl, prev⟩ := Routed.simulate (p := v.graph) ran
  have h : b.blocks.get ix = block :=
    Option.some.inj ((List.getElem?_eq_getElem ix.isLt).symm.trans found)
  subst block
  have last := Graph.Reach.more prev (.act (v.graph.code_first ix) step)
  exact ⟨ix, rfl, Graph.preservation (erasure b) (v.validated labels) last⟩

theorem checked_post (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st)
    (found : b.blocks[i]? = some block) (step : runBlock block st = some out) :
    b.outputOK block.term (Store.erase out) = true ∧
    b.closeAt block.term (Store.erase out) = true := by
  obtain ⟨ix, rfl, member⟩ := v.post_mem ran found step
  have checked := v.outputs
  simp only [Routed.checkOutputs, List.all_eq_true] at checked
  exact Bool.and_eq_true_iff.mp (checked ix (List.mem_finRange ix) _ member)

/-- A view return actually supplies a loan. Its lender survives the callee
and its source is covered by the exported origin table. -/
theorem view (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st)
    (found : b.blocks[i]? = some block) (step : runBlock block st = some out)
    (returned : block.term = .ret t)
    {elem : Nat} (result : b.types[b.result]? = some (.view elem)) :
    ∃ l, Store.fetch (temp t) out = some (.loan l) ∧ Survives b out l ∧ Reports b l := by
  have checked := (v.checked_post ran found step).1
  rw [returned, Body.outputOK] at checked
  obtain ⟨l, foundLoan, ok⟩ := output_view checked result
  obtain ⟨listed, alive⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨l, foundLoan, survives_of_check alive, reports_of_check listed⟩

/-- Every field or array element of an actual view package survives the
return. Two fields can have the same source without losing a proof for either. -/
theorem component (v : Verified b)
    (ran : Arrives b runBlock (b.start labels) i st)
    (found : b.blocks[i]? = some block) (step : runBlock block st = some out)
    (returned : block.term = .ret t)
    {shape : Shape} {sources : List Lender}
    (packed : Store.fetch (temp t) out = some (.package shape sources))
    {index : Nat} {lender : Lender} (atIndex : sources[index]? = some lender) :
    Survives b out lender ∧ ReportsAt b (shape.output index) lender := by
  have checked := (v.checked_post ran found step).1
  rw [returned, Body.outputOK] at checked
  obtain ⟨listed, alive⟩ := Bool.and_eq_true_iff.mp (output_component checked packed atIndex)
  exact ⟨survives_of_check alive, reports_of_check listed⟩

end Verified
end Blood.Compiler
