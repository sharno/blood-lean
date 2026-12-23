import Blood.Compiler.Own.Intern.Growth

namespace Blood.Compiler.Own
open Overlap (Key aliases)
namespace Intern

/-- Mutable columns observed by interning and numbering. The cache
models the root vectors and map as partial functions. -/
structure Pool where
  /-- Path rows and corresponding child lists. -/
  cells : Table
  /-- Top root ids in first-insertion order. -/
  roots : List Id
  /-- Search by base or by a parent and one new step. -/
  lookup : Index

/-- State after one successful intern operation. -/
structure Found where
  /-- The next state retains all old ordinals. -/
  pool : Pool
  /-- Either a cache hit or the id just allocated. -/
  id : Id

/-- Full representation invariant, with the machine-width condition
checked separately at the end of any monotone sequence of insertions. -/
structure Well (t : Pool) : Prop where
  /-- Physical adjacency. -/
  layout : Layout t.cells t.roots
  /-- Search index. -/
  index : Indexed t.cells t.lookup

/-- Update the parent's adjacency vector before appending a fresh leaf. -/
def attach (d : Table) (up : Id) (p : Cell) (x : Key) : Table :=
  d.set up.index { p with children := p.children ++ [nextId d] } ++ [⟨p.addr.project x, []⟩]

namespace Pool

/-- own_path_tree_new. -/
def empty : Pool := ⟨[], [], fun _ => none⟩

/-- own_path_root, including the shared arena field. -/
def root (t : Pool) (r : Root) : Found :=
  let q := Request.root (base r)
  match t.lookup q with
  | some id => ⟨t, id⟩
  | none =>
    let id := nextId t.cells
    let cells := t.cells ++ [⟨⟨r, []⟩, []⟩]
    ⟨⟨cells, t.roots ++ [id], insert t.lookup q id⟩, id⟩

/-- own_path_child. The miss case copies the parent's stored root,
which may carry an arena block different from a later request. -/
def child (t : Pool) (up : Id) (x : Key) : Option Found := do
  let q := Request.child up x
  match t.lookup q with
  | some id => return ⟨t, id⟩
  | none =>
    let p ← t.cells[up.index]?
    let id := nextId t.cells
    return ⟨⟨attach t.cells up p x, t.roots, insert t.lookup q id⟩, id⟩

/-- own_path_extend. The next lookup takes the id and pool from the
previous iteration, even if that step was a cache hit. -/
def extend (t : Pool) (up : Id) (xs : List Key) : Option Found :=
  xs.foldlM (fun state step => state.pool.child state.id step) (⟨t, up⟩ : Found)

/-- own_path_intern. -/
def intern (t : Pool) (a : Address) : Option Found :=
  let start := t.root a.root
  start.pool.extend start.id a.steps

end Pool

variable {d e : Table} {up : Id} {p : Cell}

theorem attach_length (d : Table) (up : Id) (p : Cell) (x : Key) :
    (attach d up p x).length = d.length + 1 := by simp [attach]

theorem attach_graft (read : d[up.index]? = some p) (x : Key) :
    Forest.Graft d (attach d up p x) ⟨up, p.addr⟩ ⟨nextId d, p.addr.project x⟩ := by
  have bound := (List.getElem?_eq_some_iff.mp read).choose
  constructor
  · intro children eq
    simp only at eq
    rw [read] at eq
    have same := congrArg Cell.children (Option.some.inj eq)
    simp only at same
    simp only [attach]
    rw [List.getElem?_append_left (by simpa using bound), List.getElem?_set_self bound]
    rw [same]
  · simp [attach, nextId]
  · intro i h ne
    have diff : up.index ≠ i.index := fun eq => ne (congrArg Id.mk eq.symm)
    unfold attach
    rw [List.getElem?_append_left (by simpa using h), List.getElem?_set_ne diff]
  · exact ⟨x, rfl⟩

/-- A change to non-key columns followed by a single append. -/
theorem added_append (same : ∀ i, atId e i = atId d i) (len : e.length = d.length) (a : Address) :
    Added d (e ++ [⟨a, []⟩]) (key a) := by
  intro i p
  by_cases lt : i.index < e.length
  · have ne : i ≠ nextId d := by
      intro h
      simp [h, nextId, len] at lt
    rw [← same i]
    simp only [atId, List.getElem?_append_left lt, ne, false_and, or_false]
  · have bound := Nat.le_of_not_gt lt
    by_cases equal : i.index = e.length
    · have id : i = nextId d := congrArg Id.mk (equal.trans len)
      simp [atId, len, id, nextId, eq_comm]
    · have ne : i ≠ nextId d := fun eq => equal ((congrArg Id.index eq).trans len.symm)
      simp [atId, List.getElem?_eq_none_iff.mpr
        (show (e ++ [(⟨a, []⟩ : Cell)]).length ≤ i.index by simp; omega),
        List.getElem?_eq_none_iff.mpr (show d.length ≤ i.index by omega), ne]

theorem added_attach (read : d[up.index]? = some p) (x : Key) :
    Added d (attach d up p x) (key (p.addr.project x)) := by
  apply added_append _ (by simp)
  intro i
  by_cases same : up.index = i.index
  · rw [← show up = i from congrArg Id.mk same]
    simp only [atId, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose, read]
    rfl
  · simp [atId, List.getElem?_set_ne same]

end Intern
end Blood.Compiler.Own
