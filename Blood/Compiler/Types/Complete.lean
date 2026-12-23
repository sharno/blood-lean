import Blood.Compiler.Types.Termination

/-! Exact equality for the checker and emitter work lists. -/
namespace Blood.Compiler.Types.Walk
open Arena

variable {δ : Type} {a : Arena δ} {x y fuel warm : Nat} {order : Order} {seen ps : List Pair}

/-- Two valid roots with the same unfolding. -/
private def Good (a : Arena δ) (u v : Nat) : Prop :=
  u < a.nodes.length ∧ v < a.nodes.length ∧ a.Same u a v

variable [DecidableEq δ]

private theorem children_good (valid : Closed a.nodes) (h : Good a x y) :
    ∃ kids, expand a.name a.nodes x a.name a.nodes y = some kids ∧ Every (Good a) kids := by
  obtain ⟨left, right, eq⟩ := h
  have pa := List.getElem?_eq_getElem left
  have qb := List.getElem?_eq_getElem right
  have lp := valid _ (List.mem_of_getElem? pa)
  have rq := valid _ (List.mem_of_getElem? qb)
  obtain ⟨heads, len⟩ := eq.data pa qb
  refine ⟨_, (expand_iff ..).mpr ⟨_, _, pa, qb, lp.1, heads, len, rfl⟩, ?_⟩
  intro u v mem
  obtain ⟨i, hx, hy⟩ := rows_zip.mp mem
  exact ⟨lp.2 _ (List.mem_of_getElem? hx), rq.2 _ (List.mem_of_getElem? hy),
    eq.child pa qb mem⟩

private theorem no_rejection (valid : Closed a.nodes) (ok : Every (Good a) ps) :
    run a order fuel warm seen ps ≠ some false := by
  induction fuel generalizing ps seen warm with
  | zero => cases ps <;> simp [run]
  | succ fuel ih =>
    cases ps with
    | nil => simp [run]
    | cons pair rest =>
      obtain ⟨u, v⟩ := pair
      obtain ⟨head, tail⟩ := every_cons.mp ok
      rw [run.eq_3]
      split
      · exact ih tail
      · obtain ⟨kids, res, h⟩ := children_good valid head
        rw [res]
        exact ih (every_add.mpr ⟨tail, h⟩)

/-- Acceptance is equivalent to equality of every finite observation of
the two types. This holds for every number of initial uncached expansions. -/
theorem exact_iff (valid : Closed a.nodes) (left : x < a.nodes.length) (right : y < a.nodes.length) :
    check a order x y warm = some true ↔ a.Same x a y := by
  refine ⟨sound, fun eq => ?_⟩
  have no := no_rejection (order := order) (fuel := budget a.nodes warm) (warm := warm)
    (seen := []) (ps := [(x, y)]) valid (every_cons.mpr ⟨show Good a x y from ⟨left, right, eq⟩, by simp [Every]⟩)
  change check a order x y warm ≠ some false at no
  have done := total a order x y warm
  cases h : check a order x y warm with
  | none => exact False.elim (done h)
  | some r =>
    cases r
    · exact False.elim (no h)
    · rfl

/-- A rejection has a finite distinguishing path. -/
theorem different_iff (valid : Closed a.nodes) (left : x < a.nodes.length)
    (right : y < a.nodes.length) :
    check a order x y warm = some false ↔ ∃ path, a.observe x path ≠ a.observe y path := by
  classical
  have eq := exact_iff (order := order) (warm := warm) valid left right
  have done := total a order x y warm
  rw [← Classical.not_forall]
  change check a order x y warm = some false ↔ ¬a.Same x a y
  rw [← eq]
  cases h : check a order x y warm with
  | none => exact False.elim (done h)
  | some r => cases r <;> simp

/-- The checker stack and emitter queue have the same answer with a common
definition resolver. Larger caches and delayed memoization change no result. -/
theorem order_independent (valid : Closed a.nodes) (left : x < a.nodes.length)
    (right : y < a.nodes.length) (o p : Order) (m n : Nat) :
    check a o x y m = check a p x y n := by
  have yes := (exact_iff (order := o) (warm := m) valid left right).trans
    (exact_iff (order := p) (warm := n) valid left right).symm
  have no := (different_iff (order := o) (warm := m) valid left right).trans
    (different_iff (order := p) (warm := n) valid left right).symm
  cases done : check a o x y m with
  | none => exact False.elim (total a o x y m done)
  | some r =>
    cases r
    · exact (no.mp done).symm
    · exact (yes.mp done).symm

end Blood.Compiler.Types.Walk
