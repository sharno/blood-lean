import Blood.Compiler.Own.Vacancies.Union

namespace Blood.Compiler.Own.Vacancies

variable {xs ys : List Row} {s : Slot}

/-- The first pass cannot create a witness for a missing slot. -/
theorem marked_present (xs ys : List Row) (s : Slot) :
    present (xs.map (weaken ys)) s = present xs s := by
  simp [present, List.any_map, Function.comp_def, weaken]

/-- One record for any reaching take suffices, provided every reaching
alternative agrees that this slot was vacated. -/
theorem marked_definite (xs ys : List Row) (s : Slot) :
    definite (xs.map (weaken ys)) s = (definite xs s && definite ys s) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  constructor
  · intro h
    have presentX := definite_present h
    rw [marked_present] at presentX
    have each (v : Row) (mem : v ∈ xs) (eq : v.key.slot = s) :
        v.maybe = false ∧ definite ys s = true := by
      have := (definite_iff.mp h).2 (weaken ys v) (List.mem_map_of_mem mem) eq
      simpa [weaken, eq] using this
    obtain ⟨v, hv, eq⟩ := present_iff.mp presentX
    exact ⟨definite_iff.mpr ⟨⟨v, hv, eq⟩, fun u m e => (each u m e).1⟩, (each v hv eq).2⟩
  · rintro ⟨hx, hy⟩
    refine definite_iff.mpr ⟨present_iff.mp (by rw [marked_present]; exact definite_present hx), ?_⟩
    intro v mem eq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem
    change u.key.slot = s at eq
    simp [weaken, eq, hy, (definite_iff.mp hx).2 u hu eq]

/-- A newly appended witness cannot itself establish definiteness.
Its maybe bit depends on the original prefix, even after many appends. -/
theorem appended_definite (xs ys : List Row) (s : Slot)
    (source : definite xs s = true → definite ys s = true) :
    definite (merge xs (ys.map (weaken xs))) s = definite xs s := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨⟨v, hv, eq⟩, all⟩ := definite_iff.mp h
    rcases merge_mem hv with old | new
    · exact definite_iff.mpr ⟨⟨v, old, eq⟩, fun u m => all u ((merge_prefix _ _).subset m)⟩
    · have no := all v hv eq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp new
      change u.key.slot = s at eq
      simp [weaken, eq] at no
      exact no.2
  · intro h
    obtain ⟨⟨v, hv, eq⟩, all⟩ := definite_iff.mp h
    refine definite_iff.mpr ⟨⟨v, (merge_prefix _ _).subset hv, eq⟩, ?_⟩
    intro u hu same
    rcases merge_mem hu with old | new
    · exact all u old same
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp new
      change w.key.slot = s at same
      simp [weaken, same, h, (definite_iff.mp (source h)).2 w hw same]

/-- Exact must-analysis across any two inputs, including stale duplicates
and inconsistent flags. No ordering or uniqueness premise is required. -/
theorem join_definite (xs ys : List Row) (s : Slot) :
    definite (join xs ys) s = (definite xs s && definite ys s) := by
  unfold join
  rw [appended_definite, marked_definite]
  rw [marked_definite, Bool.and_eq_true]
  exact And.right

/-- A slot in a row list can be absent, definite or uncertain. -/
inductive Status where
  /-- No record of a take. -/
  | absent
  /-- Some but not all incoming paths carry a vacancy. -/
  | possible
  /-- A matching take on every incoming path. -/
  | certain
deriving DecidableEq, Repr

/-- Interpret the whole vector at a single indexed slot. -/
def status (xs : List Row) (s : Slot) : Status :=
  if definite xs s then .certain else if present xs s then .possible else .absent

/-- Abstract union of alternatives. -/
def Status.join : Status → Status → Status
  | .absent, .absent => .absent
  | .certain, .certain => .certain
  | .absent, .certain | .certain, .absent | .possible, _ | _, .possible => .possible

theorem join_status (xs ys : List Row) (s : Slot) :
    status (join xs ys) s = (status xs s).join (status ys s) := by
  have left := @definite_present xs s
  have right := @definite_present ys s
  unfold status
  rw [join_definite, join_present]
  cases dx : definite xs s <;> cases dy : definite ys s <;>
    cases px : present xs s <;> cases py : present ys s <;> first | rfl | grind

theorem Status.assoc (a b c : Status) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem Status.comm (a b : Status) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem Status.idem (a : Status) : a.join a = a := by
  cases a <;> rfl

end Blood.Compiler.Own.Vacancies
