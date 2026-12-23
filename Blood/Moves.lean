import Blood.Model

/-! A mutable input and a stack of owned linear temporaries. A move
transfers an entire subtree. Only its exact location can be refilled. -/
namespace Blood.Moves

/-- Distinct sibling names make every path unambiguous. -/
structure Fields where
  /-- Name of the left child. -/
  left : Field
  /-- Name of the right child. -/
  right : Field
  /-- Sibling projections are distinct. -/
  distinct : left ≠ right
deriving DecidableEq

/-- The shape remains known even while a place is empty. -/
inductive Shape where
  /-- One linear resource. -/
  | atom
  /-- A product of two possibly nested records. -/
  | pair (keys : Fields) (left right : Shape)
deriving DecidableEq

/-- Execution uses resource identities as labels. Checking uses unit labels. -/
inductive Tree (α : Type) where
  /-- A moved subtree. Its children cannot be addressed individually. -/
  | hole (expected : Shape)
  /-- An owned resource. -/
  | atom (id : α)
  /-- Partial moves retain the parent and its unaffected fields. -/
  | pair (keys : Fields) (left right : Tree α)
deriving DecidableEq

variable {α : Type}

/-- Layout independent of occupancy. -/
def Tree.shape : Tree α → Shape
  | .hole expected => expected
  | .atom _ => .atom
  | .pair keys l r => .pair keys l.shape r.shape

/-- A whole-value read or move requires every leaf to be present. -/
def Tree.full : Tree α → Bool
  | .hole _ => false
  | .atom _ => true
  | .pair _ l r => l.full && r.full

/-- Resource identities in field order. Holes own nothing. -/
def Tree.ids : Tree α → List α
  | .hole _ => []
  | .atom id => [id]
  | .pair _ l r => l.ids ++ r.ids

/-- The current focus is the whole mutable input except while descending a path. -/
structure Frame (α : Type) where
  /-- Storage lent by the caller. -/
  root : Tree α
  /-- Owned arguments and temporaries, most recent first. -/
  held : List (Tree α)
  /-- Resources passed to a consuming sink, most recent batch first. -/
  spent : List α := []
deriving DecidableEq

/-- Operations at a particular place. -/
inductive Access where
  /-- Read without taking ownership. -/
  | read
  /-- Transfer a complete value to the stack. -/
  | take
  /-- Transfer the top value into a matching hole. -/
  | fill

/-- Every access has an explicit target. Consumption takes the top temporary. -/
inductive Op where
  /-- A read or transfer at a projected path. -/
  | atPath (action : Access) (path : Path)
  /-- Pass ownership to a sink, including returning an owned result. -/
  | consume

/-- A fill cannot overwrite a live linear value or change the field layout. -/
def here (a : Access) (st : Frame α) : Option (Frame α) :=
  match a with
  | .read => if st.root.full then some st else none
  | .take =>
    if st.root.full then some ⟨.hole st.root.shape, st.root :: st.held, st.spent⟩ else none
  | .fill =>
    match st.root, st.held with
    | .hole expected, value :: rest =>
      if value.full && value.shape = expected then some ⟨value, rest, st.spent⟩ else none
    | .hole _, [] | .atom _, _ | .pair .., _ => none

/-- Descend through present records only. Rebuild each ancestor on the way out. -/
def access (a : Access) : Path → Frame α → Option (Frame α)
  | [], st => here a st
  | _ :: _, ⟨.hole _, _, _⟩ | _ :: _, ⟨.atom _, _, _⟩ => none
  | key :: path, ⟨.pair keys l r, held, spent⟩ =>
    if key = keys.left then
      (access a path ⟨l, held, spent⟩).map fun s => { s with root := .pair keys s.root r }
    else if key = keys.right then
      (access a path ⟨r, held, spent⟩).map fun s => { s with root := .pair keys l s.root }
    else none

/-- A failed operation is stuck. Execution has no exit checks. -/
def step : Op → Frame α → Option (Frame α)
  | .atPath a path, st => access a path st
  | .consume, ⟨_, [], _⟩ => none
  | .consume, ⟨root, v :: rest, spent⟩ =>
    if v.full then some ⟨root, rest, v.ids ++ spent⟩ else none

/-- Both structured exits must restore the caller and discharge all temporaries. -/
inductive Exit where
  /-- Normal return. -/
  | success
  /-- Propagated typed failure. -/
  | failure

/-- Finite control flow with arbitrary branch choices and early exits. -/
inductive Flow where
  /-- Leave immediately. -/
  | exit (outcome : Exit)
  /-- Perform an operation before continuing. -/
  | next (op : Op) (rest : Flow)
  /-- The checker must consider both continuations. -/
  | branch (left right : Flow)

/-- Execute one branch at each fork using a stream of decisions. -/
def run : Flow → (Nat → Bool) → Frame α → Option (Exit × Frame α)
  | .exit tag, _, st => some (tag, st)
  | .next op rest, choices, st => (step op st).bind (run rest choices)
  | .branch l r, choices, st =>
    if choices 0 then run l (choices ∘ Nat.succ) st else run r (choices ∘ Nat.succ) st

/-- The mutable input must be whole, and no owned temporary may be abandoned. -/
def Frame.ready (st : Frame α) : Bool := st.root.full && st.held.isEmpty

/-- Check occupancy on all paths with resource identities erased. -/
def check : Flow → Frame Unit → Bool
  | .exit _, st => st.ready
  | .next op rest, st =>
    match step op st with
    | none => false
    | some s => check rest s
  | .branch l r, st => check l st && check r st

end Blood.Moves
