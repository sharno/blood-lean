import Blood.Compiler.Dataflow.Forward
import Blood.Compiler.Dataflow.Reachability

namespace Blood.Compiler.Dataflow

/-- A finite observation of a running program, driven by individual instructions. -/
structure Monitor (α σ : Type) where
  /-- Observation before any instruction executes. -/
  start : σ
  /-- Update on one instruction. -/
  step : σ → α → σ

namespace Monitor

variable {α σ : Type} (m : Monitor α σ) (g : Graph α)

/-- Combine a control-flow label with the observed value at block entry. -/
def search : Search (Nat × σ) where
  start := (g.entry, m.start)
  next pair := match g.blocks[pair.1]? with
    | none => []
    | some b => b.next.map fun j => (j, b.code.foldl m.step pair.2)

/-- Look for an instruction with the requested pre-state inside this block. -/
def matchesAt (test : σ → α → Bool) (x : σ) : List α → Bool
  | [] => false
  | a :: rest => test x a || matchesAt test (m.step x a) rest

/-- Search all reachable observations for an instruction witness. -/
def possible [DecidableEq σ] (rounds : Nat) (test : σ → α → Bool) : Bool :=
  ((m.search g).explore rounds).any fun pair =>
    g.blocks[pair.1]?.any fun b => m.matchesAt test pair.2 b.code

variable {m g} {x : σ} {i n : Nat} {test : σ → α → Bool} {code : List α}

theorem reachable :
    (m.search g).Reaches (i, x) ↔
      ∃ trace, Arrives g i trace ∧ trace.foldl m.step m.start = x := by
  constructor
  · suffices ∀ p, (m.search g).Reaches p →
        ∃ trace, Arrives g p.1 trace ∧ trace.foldl m.step m.start = p.2 from this (i, x)
    intro p h
    induction h with
    | start => exact ⟨[], .start, rfl⟩
    | @edge prev cur _ link ih =>
      obtain ⟨ops, path, eq⟩ := ih
      simp only [search] at link
      cases read : g.blocks[prev.1]? with
      | none => simp [read] at link
      | some b =>
        simp [read] at link
        obtain ⟨j, toJ, rfl⟩ := link
        exact ⟨_, .edge path read toJ, by simp [List.foldl_append, eq]⟩
  · rintro ⟨ops, path, rfl⟩
    induction path with
    | start => exact .start
    | @edge a b block xs _ read link ih =>
      refine .edge ih ?_
      simp [search, read, List.foldl_append, link]

theorem matches_iff :
    m.matchesAt test x code = true ↔
      ∃ pre op post, code = pre ++ op :: post ∧ test (pre.foldl m.step x) op = true := by
  induction code generalizing x with
  | nil => simp [matchesAt]
  | cons a rest ih =>
    rw [matchesAt, Bool.or_eq_true, ih]
    constructor
    · rintro (hit | ⟨pre, op, post, eq, yes⟩)
      · exact ⟨[], a, rest, rfl, hit⟩
      · exact ⟨a :: pre, op, post, by rw [eq]; rfl, yes⟩
    · rintro ⟨pre, op, post, eq, yes⟩
      cases pre with
      | nil => cases eq; exact .inl yes
      | cons first tail => cases eq; exact .inr ⟨tail, op, post, rfl, yes⟩

/-- A successful search produces a real path, for any search depth. -/
theorem witness [DecidableEq σ] (ok : m.possible g n test = true) :
    ∃ trace op, Before g trace op ∧ test (trace.foldl m.step m.start) op = true := by
  simp only [possible, List.any_eq_true, Option.any_eq_true, matches_iff] at ok
  obtain ⟨⟨j, x⟩, seen, b, read, pre, op, post, eq, yes⟩ := ok
  obtain ⟨prior, path, rfl⟩ := reachable.mp (Search.reached seen)
  exact ⟨prior ++ pre, op, ⟨j, b, prior, pre, post, path, read, eq, rfl⟩,
    by rw [List.foldl_append]; exact yes⟩

/-- A negative result excludes every finite path when the domain spans all
possible observations and reached block labels stay in bounds. -/
theorem possible_iff [DecidableEq σ] {domain : List (Nat × σ)}
    (bound : ∀ i x trace, Arrives g i trace → trace.foldl m.step m.start = x → (i, x) ∈ domain) :
    m.possible g domain.length test = true ↔
      ∃ trace op, Before g trace op ∧ test (trace.foldl m.step m.start) op = true := by
  refine ⟨witness, ?_⟩
  rintro ⟨trace, op, ⟨j, b, prior, pre, post, path, read, eq, rfl⟩, yes⟩
  have bounded : ∀ a, (m.search g).Reaches a → a ∈ domain := by
    rintro ⟨k, v⟩ h
    obtain ⟨ops, arr, hv⟩ := reachable.mp h
    exact bound k v ops arr hv
  simp only [possible, List.any_eq_true, Option.any_eq_true, matches_iff]
  rw [List.foldl_append] at yes
  exact ⟨(j, prior.foldl m.step m.start),
    (Search.exact bounded).mpr (reachable.mpr ⟨prior, path, rfl⟩), b, read, pre, op, post, eq, yes⟩

end Monitor
end Blood.Compiler.Dataflow
