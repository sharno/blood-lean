import Blood.Prove.Signed.Basic
import Blood.Prove.Witness.Sound

/-! Connecting the signed edge constructor to exact replay, for comparisons
with unit coefficients. The interpretation of offsets never wraps. -/
namespace Blood.Prove.Witness

/-- How the left expression compares with the right expression. -/
inductive Bound where
  /-- Strict inequality. -/
  | strict
  /-- Weak inequality. -/
  | inclusive
deriving Repr, DecidableEq

/-- The implementation first checks the difference and only then subtracts
one for a strict bound. Checking just the final result would accept more. -/
def edgeWeight (offB offA : Int64) (bound : Bound) : Option Int64 := do
  let base ← checkedSub offB offA
  match bound with
  | .strict => checkedAdd base (-1)
  | .inclusive => some base

theorem edgeWeight_exact (b a w : Int64) (kind : Bound) :
    edgeWeight b a kind = some w ↔
      Fits (b.toInt - a.toInt) ∧
      w.toInt = b.toInt - a.toInt - (if kind = .strict then 1 else 0) := by
  simp only [edgeWeight, Option.bind_eq_bind, Option.bind_eq_some_iff, checkedSub_eq]
  have negOne : (-1 : Int64).toInt = -1 := by decide
  constructor
  · rintro ⟨base, eq, result⟩
    refine ⟨by rw [← eq]; exact fits_word base, ?_⟩
    cases kind <;> simp [checkedAdd_eq, negOne] at result ⊢ <;> grind
  · rintro ⟨fits, answer⟩
    have eq : (Int64.ofInt (b.toInt - a.toInt)).toInt = b.toInt - a.toInt :=
      Int64.toInt_ofInt.trans (fits_bmod fits)
    refine ⟨_, eq, ?_⟩
    cases kind with
    | strict =>
      rw [checkedAdd_eq, eq, negOne, Int.add_neg_one]
      exact answer
    | inclusive =>
      rw [Option.some.injEq, ← Int64.toInt_inj, eq]
      simpa using answer.symm

/-- A guard before conversion to a difference constraint. -/
structure Guard where
  /-- Variable on the left. -/
  lhs : UInt32
  /-- Constant added on the left. -/
  left : Int64
  /-- Variable on the right. -/
  rhs : UInt32
  /-- Constant added on the right. -/
  right : Int64
  /-- Strict or inclusive. -/
  kind : Bound
deriving Repr, DecidableEq

/-- Mathematical meaning of a comparison. -/
def Guard.Holds (value : UInt32 → Int) (g : Guard) : Prop :=
  match g.kind with
  | .strict => value g.lhs + g.left.toInt < value g.rhs + g.right.toInt
  | .inclusive => value g.lhs + g.left.toInt ≤ value g.rhs + g.right.toInt

/-- An unrepresentable observation cannot supply a premise. -/
def Guard.edge (g : Guard) : Option Edge :=
  (edgeWeight g.right g.left g.kind).map fun w => ⟨g.lhs, g.rhs, w⟩

/-- An unrepresentable goal cannot be discharged by replay. -/
def Guard.query (g : Guard) : Option Query :=
  g.edge.map fun e => ⟨e.a, e.b, e.c⟩

variable {g : Guard} {e : Edge} {q : Query} {value : UInt32 → Int}

/-- The exact meaning of each representable edge, in both directions. -/
theorem Guard.edge_iff (ok : g.edge = some e) :
    g.Holds value ↔ value e.a - value e.b ≤ e.c.toInt := by
  obtain ⟨w, eq, rfl⟩ := Option.map_eq_some_iff.mp ok
  have weight := ((edgeWeight_exact ..).mp eq).2
  cases h : g.kind <;> simp [Guard.Holds, h] at weight ⊢ <;> omega

/-- Every active edge follows from the original guards. This also holds
for an active prefix, repeated guards and a list with overflowing offsets. -/
theorem guards_satisfy {gs : List Guard} (facts : ∀ c ∈ gs, c.Holds value) (active : Nat) :
    Satisfies (gs.filterMap Guard.edge) active value := by
  intro i _ entry valid
  obtain ⟨c, mem, built⟩ := List.mem_filterMap.mp (List.mem_of_getElem? valid)
  exact (Guard.edge_iff built).mp (facts c mem)

/-- A successful constraint witness proves the source comparison. -/
theorem guards_imply {gs : List Guard} {ids : List UInt32}
    (facts : ∀ c ∈ gs, c.Holds value) (found : g.query = some q)
    (accepted : check (gs.filterMap Guard.edge) (gs.filterMap Guard.edge).length q ids = true) :
    g.Holds value := by
  obtain ⟨entry, ok, rfl⟩ := Option.map_eq_some_iff.mp found
  exact (Guard.edge_iff ok).mpr (check_sound accepted (guards_satisfy facts _))

/-- A negative cycle over generated constraints makes the original
collection of comparisons inconsistent. -/
theorem guards_conflict {gs : List Guard} {ids : List UInt32} {lim steps : Nat} {sum : Int64}
    (accepted : cycle ⟨gs.filterMap Guard.edge, (gs.filterMap Guard.edge).length, lim⟩ ids =
      .valid sum steps) : ¬ ∃ v, ∀ c ∈ gs, c.Holds v := by
  rintro ⟨v, facts⟩
  exact cycle_unsatisfiable accepted ⟨v, guards_satisfy facts _⟩

end Blood.Prove.Witness
