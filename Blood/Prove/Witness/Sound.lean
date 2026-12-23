import Blood.Prove.Witness.Exact

namespace Blood.Prove.Witness

/-- An assignment satisfies the active constraints as inequalities over ℤ.
It has no obligation to model the inactive suffix. -/
def Satisfies (edges : List Edge) (active : Nat) (value : UInt32 → Int) : Prop :=
  ∀ i < active, ∀ e, edges[i]? = some e → value e.a - value e.b ≤ e.c.toInt

variable {g : Graph} {q : Query} {indices : List UInt32} {total : Int} {sum : Int64}
  {steps : Nat} {value : UInt32 → Int}

/-- Telescoping the actual constraints. Repeated vertices and duplicate
edge indices are allowed. The accumulator may start at an arbitrary offset. -/
theorem Path.bound {start dst : UInt32} {initial : Int}
    (path : Path g dst total start initial indices)
    (model : Satisfies g.edges g.active value) :
    initial + value start - value dst ≤ total := by
  induction indices generalizing start initial with
  | nil =>
    rw [Path] at path
    obtain ⟨rfl, rfl⟩ := path
    omega
  | cons i tail ih =>
    rw [Path] at path
    obtain ⟨active, e, found, _, _, rfl, _, rest⟩ := path
    have edge := model _ active e found
    have via := ih rest
    omega

/-- The path's returned total is itself an upper bound. -/
theorem Certificate.bound (cert : Certificate g q indices total)
    (model : Satisfies g.edges g.active value) :
    value q.src - value q.dst ≤ total := by
  simpa using cert.2.2.2.bound model

/-- Every accepted scoped witness implies the requested constraint in
**all** integer assignments satisfying the active edges. -/
theorem replay_sound (accepted : replay g q indices = .valid sum steps)
    (model : Satisfies g.edges g.active value) :
    value q.src - value q.dst ≤ sum.toInt ∧ sum.toInt ≤ q.bound.toInt ∧
    steps = indices.length := by
  obtain ⟨count, cert⟩ := replay_valid.mp accepted
  exact ⟨cert.bound model, cert.2.2.1, count⟩

/-- The private Boolean wrapper loses only the quantitative details. -/
theorem check_sound {edges : List Edge} {active : Nat}
    (accepted : check edges active q indices = true)
    (model : Satisfies edges active value) :
    value q.src - value q.dst ≤ q.bound.toInt := by
  obtain ⟨_, cert⟩ := check_iff.mp accepted
  exact Int.le_trans (cert.bound model) cert.2.2.1

/-- A successful negative-cycle replay proves that the active constraints
have no simultaneous solution over the integers. -/
theorem cycle_unsatisfiable (accepted : cycle g indices = .valid sum steps) :
    ¬ ∃ valuation, Satisfies g.edges g.active valuation := by
  obtain ⟨_, _, v, cert⟩ := cycle_valid.mp accepted
  rintro ⟨assignment, model⟩
  have closed : assignment v - assignment v ≤ sum.toInt := cert.bound model
  have negative : sum.toInt ≤ (-1 : Int64).toInt := cert.2.2.1
  have minus : (-1 : Int64).toInt = -1 := by decide
  omega

end Blood.Prove.Witness
