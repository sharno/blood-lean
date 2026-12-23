import Blood.Compiler.Types.Views

/-! Read equivalence collapses just the outer chain of shared views.
Every pair under a container or function is compared exactly. -/
namespace Blood.Compiler.Types.Views
open Walk

variable {δ : Type} {a : Arena δ} {x y z : Nat} {table : List Ty}

theorem Base.valid (b : Base table x z) : z < table.length := (base_iff.mp b).2

theorem Base.unique (p : Base table x y) (q : Base table x z) : y = z := by
  have spec := (peel_spec table x).1
  exact Tip.base.inj (Option.some.inj ((spec y).mpr p |>.symm.trans ((spec z).mpr q)))

theorem Base.finite (p : Base table x z) (cycle : Forever table x) : False := by
  have spec := peel_spec table x
  have eq := ((spec.1 z).mpr p).symm.trans (spec.2.1.mpr cycle)
  cases eq

private theorem stays (closed : Closed table) (start : x < table.length) (n : Nat) :
    Floyd.point (link table) x n < table.length := by
  induction n with
  | zero => exact start
  | succ n ih =>
    simp only [Floyd.point]
    cases edge : link table (Floyd.point (link table) x n) with
    | none => exact ih
    | some k =>
      have here := link_iff.mp edge
      exact (closed _ (List.mem_of_getElem? here)).2 k (.head _)

/-- Finite and infinite chains exhaust the possibilities on a closed table. -/
theorem classify (closed : Closed table) (start : x < table.length) :
    (∃ z, Base table x z) ∨ Forever table x := by
  obtain ⟨u, _, path⟩ := Floyd.terminates (capacity table) 16 x
  cases u with
  | cycle => exact .inr (forever_iff.mpr path)
  | stop z =>
    refine .inl ⟨z, base_iff.mpr ⟨path, ?_⟩⟩
    obtain ⟨t, rfl, _⟩ := path
    exact stays closed start t

/-- The read relation on the infinite trees of one type table. -/
inductive Read (a : Arena δ) : Nat → Nat → Prop where
  /-- Concrete types after any finite number of leading views. -/
  | finite {x y i j : Nat} :
    Base a.nodes x i → Base a.nodes y j → a.Same i a j → Read a x y
  /-- There is no non-view root on either side. -/
  | infinite {x y : Nat} : Forever a.nodes x → Forever a.nodes y → Read a x y

theorem Read.refl (valid : Closed a.nodes) (left : x < a.nodes.length) : Read a x x := by
  rcases classify valid left with ⟨_, chain⟩ | cycle
  · exact .finite chain chain (Arena.Same.refl a _)
  · exact .infinite cycle cycle

theorem Read.symm (h : Read a x y) : Read a y x := by
  cases h with
  | finite p q eq => exact .finite q p eq.symm
  | infinite p q => exact .infinite q p

theorem Read.trans (h : Read a x y) (k : Read a y z) : Read a x z := by
  cases h with
  | finite p q eq =>
    cases k with
    | finite r s eq' =>
      cases q.unique r
      exact .finite p s (eq.trans eq')
    | infinite r _ => exact False.elim (q.finite r)
  | infinite p q =>
    cases k with
    | finite r _ _ => exact False.elim (r.finite q)
    | infinite _ s => exact .infinite p s

/-- A non-view head ends the read relaxation immediately. -/
theorem read_exact (l : Base a.nodes x x) (r : Base a.nodes y y) :
    Read a x y ↔ a.Same x a y := by
  refine ⟨fun h => ?_, .finite l r⟩
  cases h with
  | finite p q eq =>
    cases l.unique p
    cases r.unique q
    exact eq
  | infinite p _ => exact False.elim (l.finite p)

/-- One leading view may be added or removed without altering read compatibility. -/
theorem read_view {child : Nat} (row : a.nodes[x]? = some (.view child)) :
    Read a x y ↔ Read a child y := by
  have hop : Forever a.nodes x ↔ Forever a.nodes child := by
    rw [forever_iff, forever_iff]
    exact ⟨fun tail n => by
      have ok := tail (n + 1)
      rw [Floyd.point_step (link_iff.mpr row)] at ok
      exact ok, Floyd.prepend (link_iff.mpr row)⟩
  constructor
  · intro h
    cases h with
    | finite p q eq =>
      cases p with
      | here _ stop => rw [link_iff.mpr row] at stop; contradiction
      | next edge base =>
        cases row.symm.trans edge
        exact .finite base q eq
    | infinite p q => exact .infinite (hop.mp p) q
  · intro h
    cases h with
    | finite p q eq => exact .finite (.next row p) q eq
    | infinite p q => exact .infinite (hop.mpr p) q

end Blood.Compiler.Types.Views
