import Blood.Compiler.Own.Numbers.Model

/-! The identity columns of mode_scan_demands and mode_propagate_ops.
Unrelated mode lattices may schedule extra sweeps, so the result has to be
invariant under all further sweeps. -/

namespace Blood.Compiler.Own.Numbers
open Vacancies (ValueId)

/-- Value identities are dense for temporaries and partial for locals. -/
structure Labels where
  /-- Non-stable locals do not carry a name. -/
  locals : List (Option ValueId)
  /-- There is a name for every temporary. -/
  temps : List ValueId
deriving DecidableEq

/-- A first literal occurrence is distinguished by its type id as well as its bits. -/
structure Literal where
  /-- The exact body type id, without structural coalescing. -/
  ty : Nat
  /-- The scalar bit pattern. -/
  bits : Nat
deriving DecidableEq

/-- State of the constant interning pass. -/
structure Constants where
  /-- Temporary ids after processing a prefix of the operations. -/
  temps : List ValueId
  /-- One entry per distinct typed bit pattern. -/
  table : List (Literal × ValueId)

namespace Context

variable (g : Context)

/-- An initial parameter and a whole-local assignment each count as a write. -/
def writes (i : Nat) : Nat :=
  (if i < g.input.params then 1 else 0) +
    (g.input.ops.countP fun
      | .fill p _ _ => g.direct p == some i
      | .read .. | .literal .. | .bind .. | .cast .. | .skip | .unknown .. => false)

/-- A local loses stability on a mutable use, a bind, or a write to any
projection in a cyclic block. -/
def unstable (i : Nat) : Bool :=
  g.input.mutations.any (fun p => g.localRoot p == some i) ||
    g.input.ops.any fun
      | .bind j => j == i
      | .fill p _ .repeated => g.localRoot p == some i
      | .fill _ _ .once | .read .. | .literal .. | .cast .. | .skip | .unknown .. => false

/-- The result of the demand scan for a local, before propagating assignments. -/
def seedLocal (i : Nat) : Option ValueId :=
  if g.writes i > 1 || g.unstable i then none else some ⟨UInt32.ofNat i⟩

/-- Reuse a name only at an identical typed literal. -/
def intern (s : Constants) (op : Op) : Option Constants := do
  match op with
  | .literal dst bits =>
    let ty ← g.input.temps[dst]?
    let original ← s.temps[dst]?
    let key := Literal.mk ty bits
    match s.table.lookup key with
    | some name => return ⟨s.temps.set dst name, s.table⟩
    | none => return ⟨s.temps, (key, original) :: s.table⟩
  | .fill .. | .bind .. | .read .. | .cast .. | .skip | .unknown .. => return s

/-- Disjoint local and temporary ordinal ranges, then typed literal interning. -/
def seed : Option Labels := do
  let nl := g.input.locals.length
  let nt := g.input.temps.length
  guard (g.input.params ≤ nl ∧ nl + nt ≤ 2^32 ∧ g.input.ops.length + 1 < 2^32)
  let first := (List.range nt).map fun j => ValueId.mk (UInt32.ofNat (nl + j))
  let literals ← g.input.ops.foldlM g.intern ⟨first, []⟩
  return ⟨(List.range nl).map g.seedLocal, literals.temps⟩

/-- Integer name forwarding uses the lossless_int_cast_tys guard. -/
def forwards (src dst : Nat) : Bool :=
  match g.format (.temp src), g.format (.temp dst) with
  | some a, some b => a.widening b
  | _, _ => false

/-- A step of the propagation sweep. Only whole-place reads and fills
can transfer local names, and casts need the integer guard. -/
def propagate (s : Labels) (op : Op) : Option Labels := do
  match op with
  | .read dst p =>
    let _ ← s.temps[dst]?
    let some i := g.direct p | return s
    let name ← s.locals[i]?
    let some x := name | return s
    return ⟨s.locals, s.temps.set dst x⟩
  | .cast dst src =>
    let _ ← s.temps[dst]?
    if !g.forwards src dst then return s
    let x ← s.temps[src]?
    return ⟨s.locals, s.temps.set dst x⟩
  | .fill p src _ =>
    let some i := g.direct p | return s
    let _ ← s.locals[i]?
    if g.writes i != 1 || g.unstable i then return s
    let x ← s.temps[src]?
    return ⟨s.locals.set i (some x), s.temps⟩
  | .literal .. | .bind .. | .skip | .unknown .. => return s

/-- Scan the flat op table in ordinal order. -/
def sweep (s : Labels) : Option Labels := g.input.ops.foldlM g.propagate s

/-- The mode fixpoint always performs at least one propagation sweep. -/
def solve : Nat → Option Labels
  | 0 => g.seed.bind g.sweep
  | n + 1 => (solve n).bind g.sweep

/-- Stop at an actual fixed point. Neither observed column participates in
the search. If the budget is too short, no result is certified. -/
def settled (budget : Nat) : Option (Nat × Labels) := do
  let n ← (List.range (budget + 1)).find? fun k =>
    (g.solve k).any fun s => g.sweep s == some s
  return (n, ← g.solve n)

/-- Compare the two observed columns and report the required number of
additional sweeps after the first one. -/
def replay (temps : List ValueId) (budget : Nat) : Option Nat := do
  let (n, result) ← g.settled budget
  guard (result = ⟨g.input.observed, temps⟩)
  return n

theorem settled_sound {budget n : Nat} {s : Labels} (h : g.settled budget = some (n, s)) :
    n ≤ budget ∧ g.solve n = some s ∧ g.sweep s = some s := by
  simp only [settled, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨k, found, out, answer, rfl, rfl⟩ := h
  have test := List.find?_some found
  have bound := List.mem_range.mp (List.mem_of_find?_eq_some found)
  simp [answer] at test
  exact ⟨Nat.le_of_lt_succ bound, answer, test⟩

theorem replay_sound {temps : List ValueId} {budget n : Nat}
    (h : g.replay temps budget = some n) :
    g.settled budget = some (n, ⟨g.input.observed, temps⟩) := by
  obtain ⟨⟨j, result⟩, found, eq⟩ := Option.bind_eq_some_iff.mp h
  by_cases hit : result = ⟨g.input.observed, temps⟩
  case neg => simp [guard, hit] at eq; contradiction
  subst result
  have same : j = n := by simpa [guard] using eq
  subst j
  exact found

theorem solve_exact {temps : List ValueId} {budget n : Nat}
    (h : g.replay temps budget = some n) {extra : Nat} (enough : n ≤ extra) :
    g.solve extra = some ⟨g.input.observed, temps⟩ := by
  obtain ⟨_, start, stable⟩ := g.settled_sound (g.replay_sound h)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le enough
  clear enough
  induction k with
  | zero => exact start
  | succ k ih => rw [Nat.add_succ, solve, ih, Option.bind_some]; exact stable

end Context
end Blood.Compiler.Own.Numbers
