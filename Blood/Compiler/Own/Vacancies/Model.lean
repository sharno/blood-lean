import Blood.Compiler.Own.Path

namespace Blood.Compiler.Own.Vacancies

/-- Value identity survives copies and injective casts of an index. -/
structure ValueId where
  /-- The payload of blood.own.ValId. -/
  raw : UInt32
deriving DecidableEq

/-- The loan guarding a take. -/
structure LoanId where
  /-- The payload of blood.cfg.LoanId. -/
  raw : UInt32
deriving DecidableEq

/-- The operation making the hole. -/
structure OpId where
  /-- The payload of blood.cfg.OpId. -/
  raw : UInt32
deriving DecidableEq

/-- A refill identifies the complete sequence of indices, in projection order. -/
structure Slot where
  /-- Ownership path after the indices are erased. -/
  path : Id
  /-- The values erased by interning the path. -/
  indices : List ValueId
deriving DecidableEq

/-- Different branches can produce distinct witnesses for the same slot. -/
structure Key where
  /-- Where a value was taken. -/
  slot : Slot
  /-- The loan that keeps this hole open. -/
  guardLoan : LoanId
  /-- The specific take operation. -/
  takeOp : OpId
deriving DecidableEq

/-- The five fields of a Vacancy, grouped by the two equality tests. -/
structure Row where
  /-- Identity retained across predecessor joins. -/
  key : Key
  /-- True when a reaching path might still have a value here. -/
  maybe : Bool
deriving DecidableEq

/-- The vector contains a take at this slot. -/
def present (xs : List Row) (s : Slot) : Bool :=
  xs.any fun v => v.key.slot == s

/-- At least one of this slot's witnesses allows an occupied alternative. -/
def uncertain (xs : List Row) (s : Slot) : Bool :=
  xs.any fun v => v.key.slot == s && v.maybe

/-- A nonempty set of witnesses, all definite. -/
def definite (xs : List Row) (s : Slot) : Bool :=
  present xs s && !uncertain xs s

/-- The compiler keeps one record per take, independent of its maybe bit. -/
def contains (xs : List Row) (key : Key) : Bool :=
  xs.any fun v => v.key == key

/-- First predecessor and subsequent predecessors share the same duplicate check. -/
def insert (xs : List Row) (v : Row) : List Row :=
  if contains xs v.key then xs else xs ++ [v]

/-- Append just the first witness for each new key, in source order. -/
def merge (xs ys : List Row) : List Row := ys.foldl insert xs

/-- First pass over the old rows. A missing or uncertain source weakens a witness. -/
def weaken (ys : List Row) (v : Row) : Row :=
  ⟨v.key, v.maybe || !definite ys v.key.slot⟩

/-- On the second pass the original length bounds every lookup. Earlier
appends in that pass cannot turn a slot into a definite one. -/
def join (xs ys : List Row) : List Row :=
  let prior := xs.map (weaken ys)
  merge prior (ys.map (weaken prior))

/-- The initial visit has a distinct effect even when the predecessor is empty. -/
inductive Entry where
  /-- No reachable predecessor has been seen. -/
  | unseen
  /-- At least one reachable predecessor has contributed. -/
  | reached (rows : List Row)
deriving DecidableEq

/-- Record a new predecessor and keep reachability even for an empty set. -/
def Entry.add : Entry → List Row → List Row
  | .unseen, src => merge [] src
  | .reached dst, src => join dst src

/-- Record a successful take on the indexed branch of flow_take. -/
def take (xs : List Row) (key : Key) : List Row :=
  if key.slot.indices.isEmpty then xs else insert xs ⟨key, uncertain xs key.slot⟩

/-- The return value and the mutated cursor of flow_refill. -/
def refill (xs : List Row) (s : Slot) : Bool × List Row :=
  if s.indices.isEmpty then (false, xs)
  else (definite xs s, xs.filter fun v => v.key.slot != s)

variable {xs ys : List Row} {s : Slot} {k : Key}

theorem contains_iff : contains xs k = true ↔ ∃ v ∈ xs, v.key = k := by
  simp [contains]

theorem present_iff : present xs s = true ↔ ∃ v ∈ xs, v.key.slot = s := by
  simp [present]

theorem uncertain_iff :
    uncertain xs s = true ↔ ∃ v ∈ xs, v.key.slot = s ∧ v.maybe = true := by
  simp [uncertain]

theorem definite_iff :
    definite xs s = true ↔ (∃ v ∈ xs, v.key.slot = s) ∧
      ∀ v ∈ xs, v.key.slot = s → v.maybe = false := by
  simp [definite, present_iff, uncertain, Bool.not_eq_true]

theorem uncertain_present (h : uncertain xs s = true) : present xs s = true := by
  obtain ⟨v, hv, rfl, _⟩ := uncertain_iff.mp h
  exact present_iff.mpr ⟨v, hv, rfl⟩

theorem definite_present (h : definite xs s = true) : present xs s = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem contains_present (h : contains xs k = true) : present xs k.slot = true := by
  obtain ⟨v, hv, rfl⟩ := contains_iff.mp h
  exact present_iff.mpr ⟨v, hv, rfl⟩

end Blood.Compiler.Own.Vacancies
