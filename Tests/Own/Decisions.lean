import Tests.Own.Source

namespace Blood.Compiler.Own.Tests.Construction
open Raw Raw.Source

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {xs : List Address}

/-- Replaying the source procedures in order. The mapping push is
provided by the driver and does not assume an answer from the model. -/
def construct (xs : List Address) : Option State :=
  makeTree.bind fun s => collect insert s xs

private theorem initial {budget : Nat} (room : budget < 2^32 - 1) :
    Ready State.empty budget :=
  ⟨rfl, by simp [Ordered, State.empty], by simpa [State.empty]⟩

theorem construct_eq (fits : ∀ a ∈ xs, Sized a.root)
    (room : Intern.cost xs < 2^32 - 1) :
    construct xs = State.empty.seed xs := by
  rw [construct, new_ok, Option.bind_some]
  exact (collect_exact (budget := 0) insert_ok (initial (by omega)) fits).1

theorem batch (fits : ∀ a ∈ xs, Sized a.root) (room : 1 + 2 * Intern.cost xs < 2^32) :
    ∃ s, construct xs = some s ∧ s.Aligned ∧ s.Accurate ∧ Ordered s.paths ∧
      Intern.seed Intern.Pool.empty xs = some ⟨s.pool, s.mapping⟩ ∧
      Intern.Complete Intern.Pool.empty xs ⟨s.pool, s.mapping⟩ ∧
      1 + 2 * s.pool.cells.length < 2^32 := by
  obtain ⟨logical, hit, verified⟩ := Intern.Well.empty.seed xs
  have cap := Intern.capacity room hit
  have run := hit
  rw [← State.empty_pool] at run
  have upper : State.empty.pool.cells.length + Intern.cost xs < 2^32 - 1 := by
    rw [State.empty_pool]
    simp [Intern.Pool.empty]
    omega
  obtain ⟨s, result, same, align, flags, ids⟩ :=
    State.seed_refines (s := State.empty) rfl (by simp [State.Accurate, State.empty]) upper run
  have order : Ordered State.empty.paths := by simp [Ordered, State.empty]
  simp only [State.empty, List.nil_append] at ids
  rw [construct_eq fits (by omega), result]
  refine ⟨s, rfl, align, flags, order.seed result, ?_⟩
  rw [same, ids]
  exact ⟨hit, verified, cap⟩

/-- No ids or tables are provided. They come from the parsed tree
initializer, root lookup, root insertion, child insertion and intern
loop. The parsed traversal and both parsed queries observe that tree. -/
def query (xs : List Address) (m n : Nat) : Option (Bool × Bool) := do
  let s ← construct xs
  let i ← s.mapping[m]?
  let j ← s.mapping[n]?
  guard (1 + 2 * s.pool.cells.length < 2^32)
  runQueries ⟨s.pool.cells, s.roots, Export.blank⟩ i j

theorem agrees (fits : ∀ a ∈ xs, Sized a.root) (room : 1 + 2 * Intern.cost xs < 2^32)
    (m n : Nat) : query xs m n = ask xs m n := by
  obtain ⟨_, run, _, _, _, same, _⟩ := batch fits room
  rw [query, ask, run, same]
  rfl

/-- Returned answers for arbitrary requests, including duplicates and
coalesced arena roots. -/
theorem decisions {a b : Address} {m n : Nat} (fits : ∀ a ∈ xs, Sized a.root)
    (room : 1 + 2 * Intern.cost xs < 2^32) (l : xs[m]? = some a) (r : xs[n]? = some b) :
    query xs m n =
      some (decide ((Intern.key a).Covers (Intern.key b)), (Intern.key a).alias (Intern.key b)) :=
  (agrees fits room m n).trans (intern_queries room l r)

theorem no_lost_overlap {a b : Address} {m n : Nat} (fits : ∀ a ∈ xs, Sized a.root)
    (room : 1 + 2 * Intern.cost xs < 2^32) (l : xs[m]? = some a) (r : xs[n]? = some b)
    (yes : a.alias b = true) : (query xs m n).map Prod.snd = some true := by
  rw [agrees fits room]
  exact no_lost_alias room l r yes

/-- All source calls in the two-phase replay, including the supplemental
paths in allocation order. -/
def replay (e : Export) : Option (State × State) := do
  let first ← construct e.initial
  let last ← collect insert first (e.cells.map Cell.addr)
  return (first, last)

private def within (a : Address) : Bool :=
  match a.root with
  | .local i | .temp i => decide (i + 1 < 2^64)
  | .arena _ => true

private theorem fits_of {a : Address} (h : within a = true) : Sized a.root := by
  unfold within at h
  cases r : a.root <;> simp [r, Sized] at h ⊢ <;> exact h

private theorem budgets : Fixtures.tables.all (fun e => decide (width e < 2^32 - 1) &&
    e.initial.all within && (e.cells.map Cell.addr).all within) = true := by decide +kernel

theorem replay_eq {e : Export} (mem : e ∈ Fixtures.tables) : replay e = build e := by
  have valid := List.all_eq_true.mp budgets _ mem
  simp only [Bool.and_eq_true, width] at valid
  obtain ⟨⟨bound, before⟩, extra⟩ := valid
  have room := of_decide_eq_true bound
  have full := initial (budget := Intern.cost (e.cells.map Cell.addr) + Intern.cost e.initial)
    (by omega)
  obtain ⟨_, next⟩ := collect_exact (xs := e.initial) insert_ok full
    (fun a h => fits_of (List.all_eq_true.mp before a h))
  rw [replay, build, construct_eq (fun a h => fits_of (List.all_eq_true.mp before a h)) (by omega)]
  cases result : State.empty.seed e.initial with
  | none => rfl
  | some first =>
    have ok := next first result
    have ready : Ready first (0 + Intern.cost (e.cells.map Cell.addr)) := by
      rw [Nat.zero_add]
      exact ok
    have last := (collect_exact (xs := e.cells.map Cell.addr) (budget := 0) insert_ok ready
      fun a h => fits_of (List.all_eq_true.mp extra a h)).1
    simp [last]

/-- Every emitted adjacency list, root, ordinal and timestamp agrees,
and the two answers are exact for all in-range compiler ids. -/
theorem all_exports {e : Export} (mem : e ∈ Fixtures.tables) (prior : Id → Stamp) :
    ∃ first last rows, replay e = some (first, last) ∧
      first.mapping <+: e.mapping ∧ last.pool.cells = e.cells ∧ last.roots = e.roots ∧
      last.mapping = first.mapping ++ (List.range e.cells.length).map Id.mk ∧
      (Euler.run traversal ⟨last.pool.cells, last.roots, prior⟩).map Euler.Tree.rows = some rows ∧
      rows.map Row.stamp = e.times ∧
      ∀ {a b : Id} {x y : Cell}, last.pool.cells[a.index]? = some x →
        last.pool.cells[b.index]? = some y →
        compare rows a b = some (decide (x.addr.Covers y.addr), x.addr.alias y.addr) := by
  rw [replay_eq mem]
  obtain ⟨first, last, rows, run, init, cells, roots, _, _, _, _, _, ids, times, same, pairs⟩ :=
    physical mem prior
  exact ⟨first, last, rows, run, init, cells, roots, ids, times, same, pairs⟩

-- An invalid base may be returned by an empty extension but must fail
-- on the first attempted parent read from an empty table.
example : project State.empty ⟨4⟩ [] = some ⟨State.empty, ⟨4⟩⟩ := by
  rw [project_ok _ _ _ (initial (by decide))]
  rfl

example : project State.empty ⟨4⟩ [.deref] = none := by
  rw [project_ok _ _ _ (initial (by decide))]
  rfl

-- Dropping the mutable argument marker changes the certificate.
private def withoutMut :=
  "priv fn own_path_extend(mut tree: OwnPathTree, base: OwnPathId, extra: [blood.PathStep]) -> OwnPathId { " ++
  "let cur = base; for step in extra { cur = own_path_child(tree, cur, step) }; cur }"

example : (Surface.parse withoutMut).isSome = true ∧
    Surface.parse withoutMut ≠ some extend.erase := by decide +kernel

end Blood.Compiler.Own.Tests.Construction
