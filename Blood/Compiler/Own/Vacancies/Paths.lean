import Blood.Compiler.Own.Vacancies.Transfer

namespace Blood.Compiler.Own.Vacancies

/-- The two events that change the element vacancy column. All other
instructions preserve it. The fill consumes the entry even on refusal. -/
inductive Event where
  /-- A guarded take at an indexed place. -/
  | remove (k : Key)
  /-- A store at a place. -/
  | store (s : Slot)
deriving DecidableEq

/-- Transfer only the vacancy column. -/
def step (xs : List Row) : Event → List Row
  | .remove k => take xs k
  | .store s => (refill xs s).2

/-- Replay one control-flow path starting with fully occupied storage. -/
def replay (events : List Event) : List Row := events.foldl step []

/-- One concrete bit per slot on one path. The last applicable event
determines its value. This semantics knows no loans or witness lists. -/
def update (s : Slot) (vacant : Bool) : Event → Bool
  | .remove k => vacant || !s.indices.isEmpty && k.slot == s
  | .store t => vacant && (s.indices.isEmpty || t != s)

/-- Test a slot after executing the path in program order. -/
def emptyAt (events : List Event) (s : Slot) : Bool := events.foldl (update s) false

variable {xs : List Row} {s : Slot}

/-- There are no uncertain witnesses before joining any alternatives. -/
def Single (xs : List Row) : Prop := ∀ v ∈ xs, v.maybe = false

theorem Single.clear (h : Single xs) (s : Slot) : uncertain xs s = false := by
  simp [uncertain, List.any_eq_false]
  intro v hv _
  exact h v hv

theorem Single.step_single (h : Single xs) (e : Event) : Single (step xs e) := by
  intro v hv
  cases e with
  | store t => exact h v (refill_mem.mp hv).1
  | remove k =>
    simp only [step, take, insert] at hv
    split at hv
    · exact h v hv
    · split at hv
      · exact h v hv
      · rcases List.mem_append.mp hv with old | new
        · exact h v old
        · obtain rfl := List.mem_singleton.mp new
          exact h.clear _

theorem Single.transfer (h : Single xs) (e : Event) (s : Slot) :
    definite (step xs e) s = update s (definite xs s) e := by
  cases e with
  | remove k =>
    by_cases same : k.slot = s
    · simp [step, take_definite, update, same, h.clear]
    · simp [step, take_definite, update, beq_eq_false_iff_ne.mpr same]
  | store t =>
    by_cases same : s = t
    · simp [step, refill_definite, update, same]
    · simp [step, refill_definite, update, bne_iff_ne.mpr same, bne_iff_ne.mpr (Ne.symm same)]

theorem path_exact (events : List Event) (s : Slot) :
    definite (replay events) s = emptyAt events s := by
  suffices ∀ xs, Single xs → definite (events.foldl step xs) s =
      events.foldl (update s) (definite xs s) from
    this [] (by simp [Single])
  induction events with
  | nil => exact fun _ _ => rfl
  | cons e rest ih =>
    intro xs h
    rw [List.foldl_cons, ih _ (h.step_single e), h.transfer, List.foldl_cons]

theorem replay_unique (events : List Event) : Unique (replay events) := by
  suffices ∀ xs, Unique xs → Unique (events.foldl step xs) from this [] (by simp [Unique])
  induction events with
  | nil => exact fun _ h => h
  | cons e rest ih =>
    intro xs h
    rw [List.foldl_cons]
    apply ih
    cases e with
    | remove k => exact take_unique h k
    | store t => exact refill_unique h t

/-- A nonempty family of reaching paths. The first visit is a copy
with key deduplication, including the case of an empty first row. -/
def incoming (first : List Event) (others : List (List Event)) : List Row :=
  (others.map replay).foldl join (Entry.unseen.add (replay first))

theorem fold_definite (xs : List Row) (updates : List (List Row)) (s : Slot) :
    definite (updates.foldl join xs) s = (definite xs s && updates.all (definite · s)) := by
  induction updates generalizing xs with
  | nil => simp
  | cons y ys ih => simp only [List.foldl_cons, ih, join_definite, List.all_cons, Bool.and_assoc]

theorem incoming_iff {first : List Event} {others : List (List Event)} :
    (refill (incoming first others) s).1 = true ↔
      s.indices ≠ [] ∧ ∀ path ∈ first :: others, emptyAt path s = true := by
  simp [refill_true, incoming, first_exact (replay_unique _), fold_definite, path_exact,
    List.all_eq_true]

/-- If an indexed refill is refused, one of the predecessor paths
still has a value. This is a path-level witness, independent of order. -/
theorem occupied_path {first : List Event} {others : List (List Event)}
    (indexed : s.indices ≠ []) :
    (refill (incoming first others) s).1 = false ↔
      ∃ path ∈ first :: others, emptyAt path s = false := by
  rw [← Bool.not_eq_true, incoming_iff]
  cases h : emptyAt first s <;> simp [indexed, h]

end Blood.Compiler.Own.Vacancies
