import Blood.Compiler.Infer.Unify.Invariant

/-! At every recursive comparison at least one side enters a child of
a concrete head. Count the heads already expanded on each side of the
active call stack. Later substitutions can increase the height of a
subtree, so a fixed height measured in the initial table is insufficient. -/
namespace Blood.Compiler.Infer.Unify
open Relation (TransGen)

/-- A path need not contain every intermediate substitution. Its entries
are distinct concrete ancestors, and all remain ancestors after a bind. -/
structure History (nodes : List Ty) (a : Arena) (x : TypeId) (xs : List Nat) : Prop where
  /-- No expanded row was charged twice on this side of the call stack. -/
  unique : xs.Nodup
  /-- Every charged row is in the body table. -/
  bounded : xs ⊆ List.range nodes.length
  /-- The current id descends from every charged row. -/
  below : ∀ i ∈ xs, TransGen (Dependency nodes a) x ⟨i⟩

variable {nodes : List Ty} {a b : Arena} {x y z : TypeId} {xs ys : List Nat}
  {p : Pair} {n : Nat} {row left right : Ty}

theorem History.empty (nodes : List Ty) (a : Arena) (x : TypeId) :
    History nodes a x [] := by
  constructor <;> simp

theorem History.length (past : History nodes a x xs) : xs.length ≤ nodes.length := by
  simpa using past.unique.length_le_of_subset past.bounded

theorem Extends.path (ab : Extends a b) (old : TransGen (Dependency nodes a) x y) :
    TransGen (Dependency nodes b) x y := by
  induction old with
  | single edge => exact .single (ab.edge edge)
  | tail _ edge ih => exact ih.tail (ab.edge edge)

theorem History.later (past : History nodes a x xs) (ab : Extends a b) :
    History nodes b x xs :=
  ⟨past.unique, past.bounded, fun i h => ab.path (past.below i h)⟩

/-- A normalized concrete head is the original node or its direct binding.
An alias canonicalization cannot produce a concrete node. -/
theorem History.head (past : History nodes a x xs) (resolved : Resolves nodes a x y)
    (plain : Concrete nodes y) : History nodes a y xs := by
  cases resolved with
  | concrete => exact past
  | unbound _ _ _ _ back => exact False.elim (plain.ne back)
  | bound row chain slot _ _ =>
    exact ⟨past.unique, past.bounded, fun i h =>
      (TransGen.single (Dependency.binding row chain slot)).trans (past.below i h)⟩

/-- A well-founded path cannot revisit an expanded ancestor. -/
theorem History.fresh (past : History nodes a x xs) (wf : Acyclic nodes a) : x.index ∉ xs := by
  intro seen
  have no : ∀ z, ¬ TransGen (Dependency nodes a) z z := by
    intro z
    exact WellFounded.induction (C := fun t => ¬ TransGen (Dependency nodes a) t t)
      (WellFounded.transGen wf) z fun t ih self => ih t self self
  exact no x (past.below _ seen)

theorem History.child (past : History nodes a x xs) (wf : Acyclic nodes a)
    (hit : nodes[x.index]? = some row) (mem : y.index ∈ row.children) :
    History nodes a y (x.index :: xs) := by
  have fresh := past.fresh wf
  have one : TransGen (Dependency nodes a) y x := .single (.child hit mem)
  refine ⟨List.nodup_cons.mpr ⟨fresh, past.unique⟩, ?_, ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).choose
    · exact past.bounded h
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact one
    · exact one.trans (past.below i h)

/-- There is a separate stack history for each argument. Only the
vertical depth is bounded, with no limit on sibling count. -/
def Enough (nodes : List Ty) (a : Arena) (p : Pair) (n : Nat) : Prop :=
  ∃ xs ys, History nodes a p.left xs ∧ History nodes a p.right ys ∧
    2 * nodes.length < xs.length + ys.length + n

theorem Enough.start (nodes : List Ty) (a : Arena) (p : Pair) {n : Nat}
    (room : 2 * nodes.length < n) : Enough nodes a p n :=
  ⟨[], [], .empty .., .empty .., by simpa⟩

theorem Enough.pos (room : Enough nodes a p n) : 0 < n := by
  obtain ⟨_, _, l, r, _⟩ := room
  have := l.length
  have := r.length
  omega

theorem Enough.later (room : Enough nodes a p n) (ab : Extends a b) : Enough nodes b p n := by
  obtain ⟨xs, ys, l, r, bound⟩ := room
  exact ⟨xs, ys, l.later ab, r.later ab, bound⟩

theorem Enough.heads (room : Enough nodes a p n) (l : Resolves nodes a p.left x)
    (r : Resolves nodes a p.right y) (lx : Concrete nodes x) (ry : Concrete nodes y) :
    Enough nodes a ⟨x, y⟩ n := by
  obtain ⟨xs, ys, lp, rp, bound⟩ := room
  exact ⟨xs, ys, lp.head l lx, rp.head r ry, bound⟩

theorem view_child (found : view row = some x) : x.index ∈ row.children := by
  cases row <;> simp [view] at found
  subst x
  simp [Ty.children, Ty.layer, Types.Layer.children]

theorem Enough.peelLeft (room : Enough nodes a p (n+1)) (wf : Acyclic nodes a)
    (hit : nodes[p.left.index]? = some row) (found : view row = some x) :
    Enough nodes a ⟨x, p.right⟩ n := by
  obtain ⟨xs, ys, l, r, bound⟩ := room
  exact ⟨_, _, l.child wf hit (view_child found), r, by simp only [List.length_cons]; omega⟩

theorem Enough.peelRight (room : Enough nodes a p (n+1)) (wf : Acyclic nodes a)
    (hit : nodes[p.right.index]? = some row) (found : view row = some x) :
    Enough nodes a ⟨p.left, x⟩ n := by
  obtain ⟨xs, ys, l, r, bound⟩ := room
  exact ⟨_, _, l, r.child wf hit (view_child found), by simp only [List.length_cons]; omega⟩

theorem children_mem {q : Pair} (member : q ∈ children left right) :
    q.left.index ∈ left.children ∧ q.right.index ∈ right.children := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  simp only [children, List.length_zipWith, Nat.lt_min] at hi
  simp [children, List.getElem_zipWith, List.getElem_mem]

theorem Enough.both (room : Enough nodes a p (n+1)) (wf : Acyclic nodes a)
    (lh : nodes[p.left.index]? = some left) (rh : nodes[p.right.index]? = some right)
    {q : Pair} (member : q ∈ children left right) : Enough nodes a q n := by
  obtain ⟨xs, ys, l, r, bound⟩ := room
  obtain ⟨i, j⟩ := children_mem member
  exact ⟨_, _, l.child wf lh i, r.child wf rh j, by simp only [List.length_cons]; omega⟩

end Blood.Compiler.Infer.Unify
