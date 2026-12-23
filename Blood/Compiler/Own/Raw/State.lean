import Blood.Compiler.Own.Raw.Slots

namespace Blood.Compiler.Own.Raw
open Overlap (Key)
open Intern (Pool Found Base Request Index Well key base nextId)

/-- The construction-time path fields used by the pinned functions.
Other metadata (packet proofs, slice element types, cell marks) is
initialized separately by domain analysis and never read here. -/
structure Path where
  /-- Full root tag, including any arena block. -/
  root : Root
  /-- Index-free steps. -/
  steps : List Key
  /-- Immediate parent, if present. -/
  up : Option Id
  /-- Cached occurrence of Element. -/
  element : Bool
  /-- Cached occurrence of Deref. -/
  deref : Bool
  /-- Inherited marker for a linear ancestor. -/
  linear : Bool
  /-- Inherited marker for a linear enum. -/
  linearEnum : Bool
  /-- Time columns at creation. -/
  stamp : Stamp
deriving DecidableEq

namespace Path

/-- A new root. -/
def fresh (r : Root) : Path := ⟨r, [], none, false, false, false, false, ⟨0, 0⟩⟩

/-- The field values assembled for a child on a cache miss. -/
def extend (p : Path) (up : Id) (x : Key) : Path :=
  ⟨p.root, p.steps ++ [x], some up, p.element || x == .element,
    p.deref || x == .deref, p.linear, p.linearEnum, ⟨0, 0⟩⟩

/-- Immutable key. -/
def addr (p : Path) : Address := ⟨p.root, p.steps⟩

/-- Cached flags exactly describe occurrences in the stored step chain. -/
def Accurate (p : Path) : Prop :=
  p.element = p.steps.contains Step.element ∧ p.deref = p.steps.contains .deref

theorem fresh_accurate (r : Root) : (fresh r).Accurate := ⟨rfl, rfl⟩

theorem extend_accurate {p : Path} (ok : p.Accurate) (up : Id) (x : Key) :
    (p.extend up x).Accurate := by
  rcases ok with ⟨elem, deref⟩
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp [extend, elem, deref] <;> grind

end Path

/-- OwnStepKey has a distinct key space from the three root stores. -/
structure StepKey where
  /-- Original parent id. -/
  up : Id
  /-- The one new step. -/
  step : Key
deriving DecidableEq

/-- Extensional contract of map get_cloned and insert. -/
abbrev Edges := StepKey → Option Id

/-- Replace one key in the child map. -/
def putEdge (edges : Edges) (k : StepKey) (i : Id) : Edges :=
  fun j => if j = k then some i else edges j

/-- Concrete columns carried through path construction. -/
structure State where
  /-- Path vector, indexed by OwnPathId. -/
  paths : List Path
  /-- Original order of CFG lookups. -/
  mapping : List Id
  /-- Two sparse vectors and the arena field. -/
  slots : Slots
  /-- Map keyed by an ordinal and a projection. -/
  children : Edges
  /-- Separate adjacency vector. -/
  lists : List (List Id)
  /-- Traversal start order. -/
  roots : List Id

/-- Actual return from a mutable call. -/
structure Answer where
  /-- The new value of tree. -/
  state : State
  /-- The returned path. -/
  id : Id

namespace State

/-- Empty tree initialization. -/
def empty : State := ⟨[], [], .empty, fun _ => none, [], []⟩

/-- Pair the two indexed vectors, retaining only the fields used by
the address model. Their alignment is proved below. -/
def cell (p : Path) (xs : List Id) : Cell := ⟨p.addr, xs⟩

/-- Lookup through the actual word representation for roots and the
independent edge map for children. -/
def lookup (s : State) : Index
  | .root b => decode (s.slots.get b)
  | .child up x => s.children ⟨up, x⟩

/-- Forget metadata and representation after the effect. -/
def pool (s : State) : Pool := ⟨s.paths.zipWith cell s.lists, s.roots, s.lookup⟩

/-- The two physical vectors have one row per id. -/
def Aligned (s : State) := s.paths.length = s.lists.length

/-- Each cache flag agrees with its projection chain. -/
def Accurate (s : State) := ∀ p ∈ s.paths, p.Accurate

theorem pool_length {s : State} (ok : s.Aligned) : s.pool.cells.length = s.paths.length := by
  simp [pool, show s.paths.length = s.lists.length from ok]

theorem empty_pool : empty.pool = Pool.empty := by
  have index : empty.lookup = fun _ => none := by
    funext q
    cases q <;> simp [lookup, empty, Slots.get_empty, decode]
  rw [pool, index]
  rfl

end State

/-- Compare a result to the logical model. -/
def Answer.found (a : Answer) : Found := ⟨a.state.pool, a.id⟩

end Blood.Compiler.Own.Raw
