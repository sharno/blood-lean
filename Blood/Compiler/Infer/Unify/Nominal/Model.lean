import Blood.Compiler.Infer.Unify.Heads

namespace Blood.Compiler.Infer.Unify.Nominal

/-- Projection of blood.Sigs observable by row_at, sig_walk and sig_hop.
Neither signature payloads nor unobserved metadata are needed. -/
structure Table where
  /-- Length of the owned signature vector. -/
  owned : Nat
  /-- Length of the shared-pool row map. -/
  mapped : Nat
  /-- The first slot names a row directly. -/
  slot : List Nat
  /-- Each later slot follows a possibly absent dependency. -/
  edges : List (List (Option Nat))
  /-- Logical lengths of possibly padded edge rows. -/
  lengths : List Nat

namespace Table

/-- A nonempty mapping determines the signature range. -/
def count (s : Table) : Nat := if s.mapped = 0 then s.owned else s.mapped

/-- Only an aligned vector of logical lengths can restrict an edge. -/
def hidden (s : Table) (r j : Nat) : Bool :=
  decide (s.lengths.length = s.edges.length) && s.lengths[r]?.any (fun n => decide (n ≤ j))

/-- An absent row, slot, dependency or logically hidden edge yields no result. -/
def hop (s : Table) (r j : Nat) : Option Nat :=
  if s.hidden r j then none else do
    let row ← s.edges[r]?
    (row[j]?).join

/-- Only the remaining path is traversed. Validate each intermediate
signature before consulting its outgoing edges, and the final one too. -/
def follow (s : Table) (r : Nat) : List Nat → Option Nat
  | [] => if r < s.count then some r else none
  | j :: js => if r < s.count then (s.hop r j).bind fun u => s.follow u js else none

/-- The caller already accounted for the prefix ending at start. -/
def walk (s : Table) (start : Nat) (p : Types.Path) (skip : Nat) : Option Nat :=
  if p.forwarded then none else s.follow start (p.slots.drop skip)

/-- Resolve a nonempty, direct slot path relative to the body. -/
def lookup (s : Table) : Signatures := fun p =>
  if p.forwarded then none else do
    let i ← p.slots.head?
    let r ← s.slot[i]?
    s.follow r p.slots.tail

theorem lookup_eq (s : Table) (p : Types.Path) : rowAt s.lookup p = s.lookup p := by
  obtain ⟨slots, forwarded⟩ := p
  cases forwarded <;> cases slots <;> rfl

/-- Semantic witness for every traversed hop, without a loop counter. -/
inductive Route (s : Table) : Nat → List Nat → Nat → Prop where
  /-- An empty path terminates at a genuine signature. -/
  | here {r} (inside : r < s.count) : Route s r [] r
  /-- A visible edge leaves an in-range row and leads to a valid suffix. -/
  | next {r i js u out} (inside : r < s.count) (edge : s.hop r i = some u)
      (more : Route s u js out) : Route s r (i :: js) out

theorem route_iff {s : Table} {r out : Nat} {xs : List Nat} :
    s.follow r xs = some out ↔ Route s r xs out := by
  induction xs generalizing r with
  | nil =>
    constructor
    · rw [follow]
      split
      · next inside => rintro h; cases h; exact .here inside
      · intro h; contradiction
    · rintro ⟨inside⟩
      simp [follow, inside]
  | cons i js ih =>
    constructor
    · rw [follow]
      split
      · next inside =>
        intro result
        obtain ⟨u, edge, tail⟩ := Option.bind_eq_some_iff.mp result
        exact .next inside edge (ih.mp tail)
      · intro h; contradiction
    · intro route
      cases route with
      | next inside edge tail =>
        rw [follow, ite_eq_left inside, edge, Option.bind_some]
        exact ih.mpr tail

end Table
end Blood.Compiler.Infer.Unify.Nominal
