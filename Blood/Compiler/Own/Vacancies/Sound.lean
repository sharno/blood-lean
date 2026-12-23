import Blood.Compiler.Own.Vacancies.Export

namespace Blood.Compiler.Own.Vacancies.Snapshot
open Dataflow (Certificate Graph Marked Block Arrives Before)

variable {t : Snapshot} {c : Certificate Instruction (List Row)}
  {p : Nat} {v : Site} {op : OpId} {a : Answer} {trace : List Instruction}

/-- Semantic obligations established without trusting any proposed row. -/
structure Checked (t : Snapshot) (c : Certificate Instruction (List Row)) : Prop where
  /-- Stored projection and ordinal tables agree. -/
  paths : t.paths.Checked
  /-- Index extraction can push on every step without overflowing. -/
  fits : ∀ b ∈ t.paths.bindings, b.place.steps.length < 2^64
  /-- The original comparison checks capacities and exact vector equality. -/
  exactRows : c.check checker = true
  /-- Each operation was decoded from the original graph. -/
  decoded : t.decode = some c
  /-- All reachable edges satisfy the inductive invariant. -/
  flow : analysis.Solution c.graph c.state
  /-- Store responses agree locally at every reached instruction. -/
  localAnswers : analysis.Local c.graph c.state (fun xs i => agrees xs i = true)

theorem sound (ok : t.check = true) : ∃ cert, t.Checked cert := by
  simp only [check, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨paths, fits⟩, cert, decoded, accept⟩ := ok
  have h := Dataflow.Certificate.sound (D := analysis) accept rfl rfl
    (fun _ _ hit => Covers.of_unchanged (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2))
  exact ⟨cert, Export.sound paths, fits, accept, decoded, h.1, h.2⟩

theorem resolve_iff :
    t.resolve p = some v ↔ v.place = p ∧
      Program.lookup t.paths.bindings t.paths.mapping t.names p = some v.slot := by
  obtain ⟨q, path, first, rest⟩ := v
  unfold resolve
  cases h : Program.lookup t.paths.bindings t.paths.mapping t.names p with
  | none => simp
  | some s =>
    obtain ⟨i, _ | ⟨x, xs⟩⟩ := s <;> simp [Site.slot]
    grind

/-- Every instruction carries a place that resolves in the original columns. -/
def resolves (t : Snapshot) : Instruction → Prop
  | .remove v _ _ | .store v _ _ =>
    Program.lookup t.paths.bindings t.paths.mapping t.names v.place = some v.slot

theorem instruction_exact {x : Operation} {y : Instruction} (h : t.instruction x = some y) :
    y.raw = x ∧ t.resolves y := by
  cases x with
  | remove | store =>
    simp only [instruction, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨site, got, rfl⟩ := h
    obtain ⟨rfl, found⟩ := resolve_iff.mp got
    exact ⟨rfl, found⟩

/-- Every successful partial projection has a pointwise inverse on the data
it returned. This preserves multiplicities and rejects dropped operations. -/
theorem decode_list {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    {erase : β → α} {P : β → Prop} (row : ∀ {x y}, f x = some y → erase y = x ∧ P y)
    (got : xs.mapM f = some ys) : ys.map erase = xs ∧ ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at got
    obtain ⟨y, hy, zs, hz, rfl⟩ := got
    have head := row hy
    have tail := ih hz
    simp [head.1, head.2, tail.1]
    exact tail.2

/-- Reconstruct the unresolved record, including its incoming status. -/
def original (r : Marked Instruction (List Row)) : Boundary :=
  let incoming := match r.input with
    | none => Entry.unseen
    | some xs => Entry.reached xs
  ⟨incoming, r.block.code.map Instruction.raw, r.block.next⟩

theorem row_exact {x : Boundary} {y : Marked Instruction (List Row)}
    (h : t.row x = some y) :
    original y = x ∧ ∀ i ∈ y.block.code, t.resolves i := by
  simp only [row, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨code, got, rfl⟩ := h
  have result := decode_list instruction_exact got
  refine ⟨?_, result.2⟩
  obtain ⟨_ | ⟨xs⟩, _, _⟩ := x <;> simp_all [original]

/-- Exact graph correspondence. No reached or unreachable block is omitted. -/
theorem Checked.graph (ok : t.Checked c) :
    c.entry = t.entry ∧ c.rows.map original = t.blocks ∧
      ∀ r ∈ c.rows, ∀ i ∈ r.block.code, t.resolves i := by
  have h := ok.decoded
  simp only [decode, Option.map_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨rows, got, rfl⟩ := h
  exact ⟨rfl, decode_list row_exact got⟩

theorem Checked.address (ok : t.Checked c) {i : Instruction}
    (visit : Before c.graph trace i) : t.resolves i := by
  obtain ⟨j, b, _, pre, post, _, read, split, _⟩ := visit.visit
  simp only [Certificate.graph, List.getElem?_map, Option.map_eq_some_iff] at read
  obtain ⟨r, hr, rfl⟩ := read
  exact ok.graph.2.2 r (List.mem_of_getElem? hr) i (by simp [split])

/-- The exact reported answer at the point of use, plus coverage of the
independently replayed execution leading to it. -/
theorem Checked.store (ok : t.Checked c)
    (visit : Before c.graph trace (.store v op a)) :
    ∃ xs, xs.length < 2^64 ∧ Covers xs (replay (trace.map Instruction.event)) ∧
      a = answer (refill xs v.slot).1 := by
  obtain ⟨xs, rel, localEq⟩ := ok.flow.before (P := fun xs i => agrees xs i = true)
    ok.localAnswers visit
  rw [replay, List.foldl_map]
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at localEq
  exact ⟨xs, localEq.1, rel, localEq.2⟩

/-- A checked IntoEmpty is justified on every reaching path, including
arbitrary repetitions of a back-edge, independently of the compiler queue. -/
theorem Checked.empty (ok : t.Checked c) (visit : Before c.graph trace (.store v op a))
    (yes : a.action = .intoEmpty) :
    a.refill = true ∧ emptyAt (trace.map Instruction.event) v.slot = true := by
  obtain ⟨xs, _, cov, rfl⟩ := ok.store visit
  have h : (refill xs v.slot).1 = true := by
    cases closed : (refill xs v.slot).1 <;> simp [answer, closed] at *
  rw [← path_exact]
  exact ⟨h, cov.slots _ (refill_true.mp h).2⟩

end Blood.Compiler.Own.Vacancies.Snapshot
