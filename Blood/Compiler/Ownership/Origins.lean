import Blood.Compiler.Ownership.Machine

namespace Blood.Compiler.Ownership
open Cleanup (State Action Event Schedule Sends step)

variable {b : Body} {s t u : State} {p q : Place} {v : Cell Place}
  {a : Action} {op : Op} {ops : List Op} {blk : Block} {pc i j dst src : Nat}
  {program : List ResourceProc} {d : ResourceProc} {call : Call}
variable {x : Subject} {path : List (Step Unit)} {l : Lender} {result row : Nat}
  {exit : Moves.Exit}

/-- A read-only result can be backed by an exclusive storage claim
when that very input was lent mutably. This never gives the result a
write capability or upgrades a forwarded shared handle. -/
def Grants (b : Body) (kind : LoanKind) (l : Lender) : Prop :=
  match kind, l with
  | .view, _ => True
  | .mut, .storage ⟨.local param, _⟩ => b.binders[param]? = some .mut
  | .mut, .storage ⟨.temp _, _⟩ | .mut, .storage ⟨.arena _, _⟩ | .mut, .held _ => False

instance (b : Body) (kind : LoanKind) (l : Lender) : Decidable (Grants b kind l) := by
  unfold Grants
  split <;> infer_instance

/-- Keep the compiler's actual kind and output path in the witness. -/
def Declared (b : Body) (path : List (Step Unit)) (l : Lender) : Prop :=
  ∃ rows, b.origins[0]? = some rows ∧ ∃ row ∈ rows,
    row.output = path ∧ Grants b row.kind l ∧ ∃ src ∈ row.sources, src.covers l

/-- The ordinary shared-origin guarantee is sufficient here too. -/
theorem declared_shared (h : ReportsAt b path l) : Declared b path l := by
  obtain ⟨rows, got, entry, mem, out, shared, source⟩ := h
  exact ⟨rows, got, entry, mem, out, by simp [Grants, shared], source⟩

/-- Every reported origin of a forwarded handle has to be shared. -/
theorem held_shared (h : Declared b path (.held p)) : ReportsAt b path (.held p) := by
  obtain ⟨rows, got, entry, mem, out, allowed, source⟩ := h
  refine ⟨rows, got, entry, mem, out, ?_, source⟩
  cases kind : entry.kind with
  | view => rfl
  | «mut» => rw [kind] at allowed; contradiction

/-- A loan must both survive the current call and be described by
one of the exported alternatives for this precise result position. -/
def checkLoan (b : Body) (out : Store Unit) (path : List (Step Unit)) (l : Lender) : Bool :=
  b.survives out l && (b.origins[0]?).any fun rows => rows.any fun row =>
    row.output == path && decide (Grants b row.kind l) && row.sources.any (·.matchesLoan l)

theorem checked_loan (ok : checkLoan b (Store.erase s.store) path l = true) :
    Survives b s.store l ∧ Declared b path l := by
  simp only [checkLoan, Option.any_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨live, rows, found, entry, mem, ⟨out, grant⟩, claim, member, covered⟩ := ok
  exact ⟨survives_of_check live, rows, found, entry, mem, out, grant, claim, member,
    source_covers covered⟩

/-- Return, failure and package checks share the ordinary verifier's
shape rules. Only the lender permissions differ. -/
def output (b : Body) (term : Term) (s : State) : Bool :=
  b.outputWith (checkLoan b (Store.erase s.store)) term (Store.erase s.store)

theorem view (ok : output b (.ret result) s = true)
    {elem : Nat} (ty : b.types[b.result]? = some (.view elem)) :
    ∃ lender, Store.fetch (temp result) s.store = some (.loan lender) ∧
      Survives b s.store lender ∧ Declared b [] lender := by
  obtain ⟨lender, returned, live⟩ := output_view ok ty
  exact ⟨lender, returned, checked_loan live⟩

theorem component (ok : output b (.ret result) s = true)
    {shape : Shape} {sources : List Lender}
    (packed : Store.fetch (temp result) s.store = some (.package shape sources))
    (member : sources[i]? = some l) :
    Survives b s.store l ∧ Declared b (shape.output i) l :=
  checked_loan (output_component ok packed member)

end Blood.Compiler.Ownership
