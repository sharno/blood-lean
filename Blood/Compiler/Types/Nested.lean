import Blood.Compiler.Types.Checking

/-! Which conversions can pass through a parameter, field or result type?
These consequences concern type equality. Separate coercions and inference
of unification variables require their own rules. -/
namespace Blood.Compiler.Types
open Views

variable {δ : Type} {a : Arena δ} {x y u v i : Nat} {p q : Ty}

private theorem nonview (row : a.nodes[x]? = some p) (h : p.layer.label a.name ≠ .view) :
    Base a.nodes x x := by
  refine .here (List.getElem?_eq_some_iff.mp row).choose ?_
  cases eq : link a.nodes x with
  | none => rfl
  | some j =>
    have same := Option.some.inj (row.symm.trans (link_iff.mp eq))
    rw [same] at h
    exact False.elim (h rfl)

/-- A view can never be identical as written to a non-view head. -/
theorem view_ne {elem : Nat} (left : a.nodes[x]? = some (.view elem))
    (right : a.nodes[y]? = some q) (head : q.layer.label a.name ≠ .view) :
    ¬a.Same x a y :=
  fun eq => head (eq.data left right).1.symm

/-- After the leading views have been consumed, even a read must compare
every child exactly. The index may be the result slot of a function. -/
theorem invariant_child {r : Rule} (rel : Related a x y r)
    (left : a.nodes[x]? = some p) (right : a.nodes[y]? = some q)
    (lp : p.layer.label a.name ≠ .view) (rq : q.layer.label a.name ≠ .view)
    (first : p.children[i]? = some u) (second : q.children[i]? = some v) :
    a.Same u a v := by
  have strict : a.Same x a y := by
    cases r with
    | collapse => exact (read_exact (nonview left lp) (nonview right rq)).mp rel
    | distinct | exact => exact rel
  exact strict.child left right (Arena.rows_zip.mpr ⟨i, first, second⟩)

variable [DecidableEq δ]

/-- Exact test of the view versus non-view distinction for parameter
conventions. Both mutation and ownership transfer require a match. -/
theorem binder_view (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (l : a.nodes[x]? = some (.view y)) (r : a.nodes[y]? = some q)
    (h : q.layer.label a.name ≠ .view) (b : Binder) :
    compareRoots a x y (Rel.ofBinder b).rule = some .same ↔ b = .view := by
  have ly := (List.getElem?_eq_some_iff.mp r).choose
  rw [(compare_correct valid small (List.getElem?_eq_some_iff.mp l).choose ly _).accepts]
  cases b with
  | view => exact iff_of_true ((read_view l).mpr (Read.refl valid ly)) rfl
  | «mut» | move => exact iff_of_false (view_ne l r h) (by decide)

/-- Exchanging any exact child for a view of that child is rejected.
This covers type arguments and signature results as well as elements. -/
theorem reject_nested (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (left : a.nodes[x]? = some p) (right : a.nodes[y]? = some q)
    (lp : p.layer.label a.name ≠ .view) (rq : q.layer.label a.name ≠ .view)
    (first : p.children[i]? = some u) (second : q.children[i]? = some v)
    {child : Ty} (borrow : a.nodes[u]? = some (.view v)) (own : a.nodes[v]? = some child)
    (hv : child.layer.label a.name ≠ .view) (r : Rule) :
    compareRoots a x y r = some .differ := by
  have ok := compare_correct (a := a) valid small
    (List.getElem?_eq_some_iff.mp left).choose (List.getElem?_eq_some_iff.mp right).choose r
  exact ok.rejects.mpr (fun h => view_ne borrow own hv
    (invariant_child h left right lp rq first second))

end Blood.Compiler.Types
