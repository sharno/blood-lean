import Blood.Compiler.Control

/-! Lifetimes for scoped arena slices. Concrete handles retain their
allocation identity after a pop. The finite checker instead invalidates
every slot that held a pointer into the popped arena. -/
namespace Blood.Compiler.Region

/-- One dynamic incarnation of a syntactic arena site. -/
structure Ticket where
  /-- Unique among all live scopes and all stored handles at entry. -/
  serial : Nat
deriving DecidableEq

/-- The projection keeps initialized scalars and the identity of the
allocation backing each handle. An expired handle may still occupy a slot. -/
inductive Cell (α : Type) where
  /-- An empty or invalidated slot. -/
  | vacant
  /-- A non-borrowing scalar. -/
  | bits
  /-- A slice allocated under a particular dynamic arena. -/
  | slice (site : Nat) (ticket : α)
deriving DecidableEq

/-- An activation stack together with local and temporary slots.
Only direct roots carry pointers in this fragment. -/
structure State (α : Type) where
  /-- Innermost provider first. -/
  stack : List (Nat × α)
  /-- At most one entry per initialized root in a reachable state. -/
  slots : List (Root × Cell α)
deriving DecidableEq

variable {α : Type}

/-- A slot can be observed only while its exact provider is present. -/
def Cell.live [DecidableEq α] (stack : List (Nat × α)) : Cell α → Bool
  | .vacant => false
  | .bits => true
  | .slice i t => decide (stack.lookup i = some t)

/-- Remove a ticket without testing for lifetime expiry. -/
def Cell.hide : Cell Ticket → Cell Unit
  | .vacant => .vacant
  | .bits => .bits
  | .slice i _ => .slice i ()

/-- An expired pointer is represented by a vacant slot in the checker. -/
def Cell.erase (stack : List (Nat × Ticket)) (v : Cell Ticket) : Cell Unit :=
  if v.live stack then v.hide else .vacant

/-- The finite representation of a concrete activation. -/
def State.erase (s : State Ticket) : State Unit :=
  ⟨s.stack.map (fun (i, _) => (i, ())), s.slots.map (fun (r, v) => (r, v.erase s.stack))⟩

/-- Read the cell if its binding and its active incarnation both exist. -/
def State.read [DecidableEq α] (s : State α) (r : Root) : Option (Cell α) :=
  (s.slots.lookup r).filter (Cell.live s.stack)

/-- New bindings shadow a prior root, without accumulating a log in loops. -/
def State.put (s : State α) (r : Root) (v : Cell α) : State α :=
  {s with slots := (r, v) :: s.slots.filter (fun p => p.1 != r)}

/-- End a set of locals without touching temporary registers. -/
def State.clear (s : State α) (ids : List Nat) : State α :=
  {s with slots := s.slots.filter fun (r, _) => match r with
    | .local i => !ids.contains i
    | .temp _ | .arena _ => true}

/-- The symbolic machine drops all handles at a region boundary. -/
def Cell.retire (site : Nat) : Cell Unit → Cell Unit
  | .slice i tag => if i = site then .vacant else .slice i tag
  | .bits => .bits
  | .vacant => .vacant

private def serial : Cell Ticket → Nat
  | .slice _ tag => tag.serial
  | .bits | .vacant => 0

/-- Freshness includes stale handles, even if the same site is entered
again and even if a new allocation reuses its predecessor's address. -/
def State.fresh (s : State Ticket) : Ticket :=
  ⟨(s.slots.map (fun p => serial p.2)).sum + (s.stack.map (fun p => p.2.serial)).sum + 1⟩

private theorem member_le_sum {ns : List Nat} {n : Nat} (mem : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · have := ih h
      omega

theorem State.fresh_slot {s : State Ticket} {r : Root} {i : Nat} {t : Ticket}
    (mem : (r, Cell.slice i t) ∈ s.slots) : s.fresh ≠ t := by
  have bound := member_le_sum (List.mem_map_of_mem (f := fun p : Root × Cell Ticket => serial p.2) mem)
  change t.serial ≤ _ at bound
  intro eq
  have val := congrArg Ticket.serial eq
  simp only [fresh] at val
  omega

theorem State.fresh_scope {s : State Ticket} {i : Nat} {t : Ticket}
    (mem : (i,t) ∈ s.stack) : s.fresh ≠ t := by
  have bound := member_le_sum (List.mem_map_of_mem (f := fun p : Nat × Ticket => p.2.serial) mem)
  change t.serial ≤ _ at bound
  intro eq
  have val := congrArg Ticket.serial eq
  simp only [fresh] at val
  omega

/-- Concrete and abstract policies share all other instruction semantics. -/
structure Policy (α : Type) where
  /-- Identity chosen for a new activation. -/
  issue : State α → α
  /-- Local effect of a pop on stored handles. -/
  release : Nat → Cell α → Cell α

/-- A real pop frees the arena without rewriting any retained pointers. -/
def runtime : Policy Ticket := ⟨State.fresh, fun _ => id⟩

/-- Static execution uses only site identities and eagerly revokes old loans. -/
def checker : Policy Unit := ⟨fun _ => (), Cell.retire⟩

/-- A site may be visited repeatedly but cannot be re-entered while active. -/
def State.enter (s : State α) (p : Policy α) (i : Nat) : Option (State α) :=
  if (s.stack.lookup i).isSome then none
  else some {s with stack := (i, p.issue s) :: s.stack}

/-- Region exit is strictly nested. The tail check lets the transition
also reject malformed input stacks that contain duplicate sites. -/
def State.leave (s : State α) (p : Policy α) (i : Nat) : Option (State α) := do
  let (j, _) :: rest := s.stack | none
  if i = j ∧ (rest.lookup i).isNone then
    return ⟨rest, s.slots.map fun (r, v) => (r, p.release i v)⟩
  else none

theorem lookup_mem {κ : Type} [DecidableEq κ] {pairs : List (κ × α)} {key : κ} {v : α}
    (h : pairs.lookup key = some v) : (key,v) ∈ pairs := by
  induction pairs with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨k, a⟩ := pair
    by_cases eq : key = k
    · subst k
      simp at h
      simp [h]
    · have ne : (key == k) = false := by simp [eq]
      exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup_cons, ne] using h))

/-- A stale slice cannot be read immediately after re-entering its site.
The old pointer is unchanged in the concrete slot. -/
theorem no_revival {s out : State Ticket} {r : Root} {i : Nat} {ticket : Ticket}
    (saved : s.slots.lookup r = some (.slice i ticket)) (start : s.enter runtime i = some out) :
    out.read r = none := by
  unfold State.enter at start
  split at start
  · contradiction
  · cases start
    have distinct := State.fresh_slot (lookup_mem saved)
    simp [State.read, saved, Cell.live, runtime, distinct]

end Blood.Compiler.Region
