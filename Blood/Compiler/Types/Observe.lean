import Blood.Compiler.Types.Exact

/-! The type denoted by a root may have an infinite unfolding. Its meaning
is given by all finite observations, with no choice of recursion bound. -/
namespace Blood.Compiler.Types

/-- The name environment and the nodes sharing that environment. -/
structure Arena (δ : Type) where
  /-- Ordered type rows. -/
  nodes : List Ty
  /-- Definition reached by a path, relative to this arena. -/
  name : Path → δ

namespace Arena

variable {δ : Type} {a b c : Arena δ} {x y z : Nat}

/-- Follow a sequence of child positions. A path outside the tree has no
observation. Arity is visible even at a node with no requested children. -/
def observe (a : Arena δ) (x : Nat) : List Nat → Option (Label δ × Nat)
  | [] => a.nodes[x]?.map fun t => (t.layer.label a.name, t.children.length)
  | i :: rest => do
    let t ← a.nodes[x]?
    let k ← t.children[i]?
    observe a k rest

/-- Equality of the potentially infinite labeled trees. -/
def Same (a : Arena δ) (x : Nat) (b : Arena δ) (y : Nat) : Prop :=
  ∀ path, a.observe x path = b.observe y path

theorem Same.refl (a : Arena δ) (x : Nat) : a.Same x a x := fun _ => rfl

theorem Same.symm (h : a.Same x b y) : b.Same y a x := fun path => (h path).symm

theorem Same.trans (p : a.Same x b y) (q : b.Same y c z) : a.Same x c z :=
  fun path => (p path).trans (q path)

theorem rows_zip {xs ys : List Nat} {u v : Nat} :
    (u, v) ∈ xs.zip ys ↔ ∃ i : Nat, xs[i]? = some u ∧ ys[i]? = some v := by
  constructor
  · intro m
    obtain ⟨i, valid, present⟩ := List.mem_iff_getElem.mp m
    rw [List.getElem_zip] at present
    cases present
    exact ⟨i, List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩
  · rintro ⟨i, p, q⟩
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp p
    obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.mp q
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, List.getElem_zip⟩

variable {p q : Ty}

theorem Same.data (h : a.Same x b y) (pa : a.nodes[x]? = some p) (qb : b.nodes[y]? = some q) :
    p.layer.label a.name = q.layer.label b.name ∧ p.children.length = q.children.length := by
  simpa [observe, pa, qb] using h []

theorem Same.child (h : a.Same x b y) (pa : a.nodes[x]? = some p) (qb : b.nodes[y]? = some q)
    {u v : Nat} (mem : (u, v) ∈ p.children.zip q.children) : a.Same u b v := by
  obtain ⟨i, lp, rq⟩ := rows_zip.mp mem
  intro path
  simpa [observe, pa, qb, lp, rq] using h (i :: path)

/-- A local test that implies agreement down one more edge. -/
def Matches (a b : Arena δ) (R : Nat → Nat → Prop) (x y : Nat) : Prop :=
  ∃ p q : Ty, a.nodes[x]? = some p ∧ b.nodes[y]? = some q ∧
    p.layer.label a.name = q.layer.label b.name ∧ p.children.length = q.children.length ∧
    ∀ u v, (u, v) ∈ p.children.zip q.children → R u v

theorem Matches.next {R : Nat → Nat → Prop} (m : a.Matches b R x y) {path : List Nat}
    (ih : ∀ u v, R u v → a.observe u path = b.observe v path) (i : Nat) :
    a.observe x (i :: path) = b.observe y (i :: path) := by
  obtain ⟨p, q, pa, qb, _, len, kids⟩ := m
  by_cases h : i < p.children.length
  · have k : i < q.children.length := len ▸ h
    have lp := List.getElem?_eq_getElem h
    have rq := List.getElem?_eq_getElem k
    simpa [observe, pa, qb, lp, rq] using ih _ _ (kids _ _ (rows_zip.mpr ⟨i, lp, rq⟩))
  · have k : q.children.length ≤ i := by omega
    simp [observe, pa, qb, List.getElem?_eq_none (Nat.le_of_not_lt h), List.getElem?_eq_none k]

/-- Bisimulation principle. A relation closed under observations and
corresponding children is contained in tree equality, including on cycles. -/
theorem coinduct {R : Nat → Nat → Prop} (closed : ∀ u v, R u v → a.Matches b R u v)
    (pair : R x y) : a.Same x b y := by
  intro path
  induction path generalizing x y with
  | nil =>
    obtain ⟨_, _, pa, qb, heads, len, _⟩ := closed x y pair
    simp [observe, pa, qb, heads, len]
  | cons i rest ih => exact (closed x y pair).next (fun _ _ h => ih h) i

theorem matches_iff (left : x < a.nodes.length) (right : y < b.nodes.length) :
    a.Matches b (fun u v => a.Same u b v) x y ↔ a.Same x b y := by
  constructor
  · intro m path
    cases path with
    | nil =>
      obtain ⟨_, _, pa, qb, heads, len, _⟩ := m
      simp [observe, pa, qb, heads, len]
    | cons i rest => exact m.next (fun _ _ h => h rest) i
  · intro h
    have pa := List.getElem?_eq_getElem left
    have qb := List.getElem?_eq_getElem right
    exact ⟨_, _, pa, qb, (h.data pa qb).1, (h.data pa qb).2, fun _ _ => h.child pa qb⟩

end Arena
end Blood.Compiler.Types
