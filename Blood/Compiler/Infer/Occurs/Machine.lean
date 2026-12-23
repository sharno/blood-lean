import Blood.Compiler.Infer.Occurs.Graph

namespace Blood.Compiler.Infer.Occurs

/-- Path compression and scratch writes have distinct invariants. -/
structure State where
  /-- The inference arena, including its transaction state. -/
  arena : Arena
  /-- Stamps and queue survive from one search to the next. -/
  scratch : Scratch
deriving DecidableEq, Repr

/-- A body visit either finds the needle or advances the queue cursor. -/
inductive Step where
  /-- Exit the loop immediately. -/
  | found
  /-- Continue at the next entry. -/
  | advance
deriving DecidableEq

/-- Counting children in every row includes repetitions, even references
to absent rows. It does not expand shared nodes. -/
def edges (nodes : List Ty) : Nat := (nodes.map (fun x => x.children.length)).sum

/-- One iteration for the seed, one for each possible edge, and the
last equality test that detects an empty queue. -/
def fuel (nodes : List Ty) : Nat := 2 + edges nodes

namespace State

/-- The only effect of resolving a type is possible path compression. -/
def resolve (s : State) (nodes : List Ty) (ty : TypeId) : TypeId × State :=
  let (cur, a) := s.arena.resolve nodes ty
  (cur, ⟨a, s.scratch⟩)

/-- Visiting a variable compares its representative. Other rows
append all their children, retaining even repeated ids. -/
def expand (s : State) (needle : Var) (row : Ty) : Step × State :=
  match variableOf row with
  | some v =>
    let (root, a) := s.arena.lookup v
    (if root = needle then .found else .advance, ⟨a, s.scratch⟩)
  | none => (.advance, ⟨s.arena, s.scratch.enqueue (row.children.map TypeId.mk)⟩)

/-- Ignore an invalid or previously visited resolved id. -/
def visit (s : State) (nodes : List Ty) (needle : Var) (k : Nat) : Step × State :=
  match nodes[k]? with
  | none => (.advance, s)
  | some row =>
    if s.scratch.visited k then (.advance, s)
    else expand ⟨s.arena, s.scratch.mark k⟩ needle row

/-- Read a queue entry, resolve it, and key its visit by the result. -/
def step (s : State) (nodes : List Ty) (needle : Var) (t : TypeId) : Step × State :=
  let (cur, post) := s.resolve nodes t
  post.visit nodes needle cur.index

/-- The queue is append-only. A malformed cursor cannot masquerade as
a completed walk. The budget is separate from the cursor. -/
def scan (nodes : List Ty) (needle : Var) : Nat → Nat → State → Option (Bool × State)
  | 0, _, _ => none
  | n+1, i, s => do
    if i = s.scratch.work.length then return (false, s)
    let item ← s.scratch.work[i]?
    match s.step nodes needle item with
    | (.found, post) => return (true, post)
    | (.advance, post) => scan nodes needle n (i+1) post

/-- A variable or childless node needs no scratch reset. -/
def dispatch (s : State) (nodes : List Ty) (needle : Var) (first : TypeId) :
    Option (Bool × State) :=
  match nodes[first.index]? with
  | none => some (false, s)
  | some row =>
    match variableOf row with
    | some v =>
      let (root, a) := s.arena.lookup v
      some (decide (root = needle), ⟨a, s.scratch⟩)
    | none =>
      if row.children.isEmpty then some (false, s)
      else scan nodes needle (fuel nodes) 0 ⟨s.arena, s.scratch.start nodes.length first⟩

/-- The original variable is itself resolved through the forest before
searching, even if the type argument turns out to be malformed. -/
def occurs (s : State) (nodes : List Ty) (v : Var) (ty : TypeId) : Option (Bool × State) :=
  let (needle, a) := s.arena.lookup v
  let (first, b) := a.resolve nodes ty
  dispatch ⟨b, s.scratch⟩ nodes needle first

end State

theorem Graph.cost_eq (g : Graph) (n : Nat) (bound : n ≤ g.nodes.length) :
    g.cost (fun _ => false) n = edges (g.nodes.take n) := by
  induction n with
  | zero => simp [Graph.cost, edges]
  | succ n ih =>
    rw [Graph.cost, ih (Nat.le_of_succ_le bound), List.take_succ_eq_append_getElem bound]
    simp only [Graph.children, edges, List.getElem?_eq_getElem bound, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_singleton, List.length_map]
    rfl

theorem Graph.capacity_eq (g : Graph) : g.capacity = 1 + edges g.nodes := by
  rw [capacity, g.cost_eq _ (Nat.le_refl _), List.take_length]

theorem Graph.fuel_eq (g : Graph) : fuel g.nodes = g.capacity + 1 := by
  rw [g.capacity_eq, fuel]
  omega

end Blood.Compiler.Infer.Occurs
