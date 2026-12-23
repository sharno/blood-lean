import Tests.Vacancies.Source
import Blood.Compiler.Own.Vacancies.Program.Result
import Blood.Compiler.Own.Vacancies.Capacity

namespace Blood.Compiler.Own.Vacancies.Tests
open Surface.Tests
open Prove.Source.Typed.Control (Routine)
open Program (runtime)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Each leaf runs its own source check with no function imports available. -/
def calls : Program.Imports where
  same := fun a b =>
    Program.same.checked (excerpt solve 1 3) (runtime {}) 0 (a, b, ())
  slot := fun v i xs =>
    Program.slot.checked (excerpt solve 5 7) (runtime {}) 0 (v, i, xs, ())
  path := fun g d p =>
    Program.path.checked (excerpt Flow.Tests.slots 2 4) (runtime {}) 0 (g, d, p, ())
  indices := fun g m p =>
    Program.indices.checked (excerpt transfer 1 7) (runtime {}) 0 (g, m, p, ())

theorem comparisons : Program.Comparisons calls := by
  constructor
  · intro a b
    dsimp only [calls]
    rw [Routine.checked_eq (fn := Program.same) same_source]
    exact Program.same_exact ..
  · intro v i xs
    dsimp only [calls]
    rw [Routine.checked_eq (fn := Program.slot) slot_source]
    exact Program.slot_exact ..

variable {g : List Binding} {d : List Id} {m : List ValueId} {p : Nat} {s : Slot}

theorem reads (fits : ∀ b ∈ g, b.place.steps.length < 2^64) : Program.Reads calls g := by
  refine ⟨comparisons, ?_, ?_⟩
  · intro mapping place
    dsimp only [calls]
    rw [Routine.checked_eq (fn := Program.path) path_source]
    exact Program.path_exact ..
  · intro values place
    dsimp only [calls]
    rw [Routine.checked_eq (fn := Program.indices) indices_source]
    exact Program.indices_exact _ _ _ _ fits

/-- Project just the observable outputs of the source refill. -/
def fill (g : List Binding) (d : List Id) (m : List ValueId) (p : Nat) (xs : List Row) :
    Option (Bool × List Row) :=
  (Program.refill.checkedMut (excerpt transfer 10 25) (runtime calls) 0
    (g, d, m, xs, p, ())).map fun (answer, _, _, _, ys, _, _) => (answer, ys)

theorem fill_exact (fits : ∀ b ∈ g, b.place.steps.length < 2^64)
    (hit : Program.lookup g d m p = some s) (xs : List Row) (room : xs.length < 2^64) :
    fill g d m p xs = some (refill xs s) := by
  rw [fill, Routine.checkedMut_eq (fn := Program.refill) refill_source,
    Program.refill_exact (reads fits) hit xs room]
  rfl

theorem fill_missing (fits : ∀ b ∈ g, b.place.steps.length < 2^64)
    (miss : Program.lookup g d m p = none) (xs : List Row) :
    fill g d m p xs = if xs.isEmpty then some (false, []) else none := by
  rw [fill, Routine.checkedMut_eq (fn := Program.refill) refill_source]
  cases xs with
  | nil => rfl
  | cons v rest => rw [Program.refill_missing (reads fits) miss]; rfl

/-- Run the actual join in an arbitrary table and observe all blocks. -/
def updateBlock (blocks : List (List Row)) (i : Nat) (src : List Row) (first : Bool) :
    Option (Bool × List (List Row)) :=
  (Program.join.checkedMut (excerpt solve 12 54) (runtime calls) 0
    (blocks, i, src, first, ())).map fun (changed, final, _) => (changed, final)

theorem reached (before after : List (List Row)) (xs ys : List Row)
    (bound : xs.length + ys.length < 2^64) :
    updateBlock (before ++ xs :: after) before.length ys false =
      some (decide (join xs ys ≠ xs), before ++ join xs ys :: after) := by
  rw [updateBlock, Routine.checkedMut_eq (fn := Program.join) join_source,
    Program.join_reached comparisons before after xs ys bound]
  rfl

theorem initial (before after : List (List Row)) (ys : List Row)
    (ok : Unique ys) (bound : ys.length < 2^64) :
    updateBlock (before ++ [] :: after) before.length ys true =
      some (decide (ys ≠ []), before ++ ys :: after) := by
  rw [updateBlock, Routine.checkedMut_eq (fn := Program.join) join_source,
    Program.join_first comparisons before after ys ok bound]
  rfl

/-- Join a single selected row. Reject a missing or additional output block. -/
def edge (xs ys : List Row) (first : Bool) : Option (List Row) := do
  let (_, [out]) ← updateBlock [xs] 0 ys first | none
  return out

theorem later_exact (xs ys : List Row) (bound : xs.length + ys.length < 2^64) :
    edge xs ys false = some (join xs ys) := by
  rw [edge]
  erw [reached [] [] xs ys bound]
  rfl

theorem edges_exact (xs : List Row) (updates : List (List Row))
    (bound : xs.length + cost updates < 2^64) :
    updates.foldlM (fun old src => edge old src false) xs = some (updates.foldl join xs) := by
  induction updates generalizing xs with
  | nil => rfl
  | cons y ys ih =>
    have size : cost (y :: ys) = y.length + cost ys := by simp [cost]
    rw [size] at bound
    rw [List.foldlM_cons, later_exact _ _ (by omega), List.foldl_cons]
    exact ih _ (by have := join_length xs y; omega)

/-- Replay the joins and final refill through the source-checked bodies. -/
def analyze (g : List Binding) (d : List Id) (m : List ValueId) (p : Nat)
    (first : List Event) (others : List (List Event)) : Option (Bool × List Row) := do
  let start ← edge [] (replay first) true
  let xs ← (others.map replay).foldlM (fun old src => edge old src false) start
  fill g d m p xs

theorem analyze_exact (fits : ∀ b ∈ g, b.place.steps.length < 2^64)
    (hit : Program.lookup g d m p = some s) (first : List Event) (others : List (List Event))
    (room : ((first :: others).map List.length).sum < 2^64) :
    analyze g d m p first others = some (refill (incoming first others) s) := by
  simp only [List.map_cons, List.sum_cons] at room
  have small := replay_length first
  have total := cost_replay others
  have start : edge [] (replay first) true = some (replay first) := by
    rw [edge]
    erw [initial [] [] _ (replay_unique first) (by omega)]
    rfl
  rw [analyze, start, incoming, first_exact (replay_unique _)]
  simp only [Option.bind_eq_bind, Option.bind_some, edges_exact _ _ (by omega :
    (replay first).length + cost (others.map replay) < 2^64)]
  exact fill_exact fits hit _ (by have := fold_length (replay first) (others.map replay); omega)

/-- The complete source answer for any represented family of predecessor
paths. The identity column and event sequences are explicit inputs. -/
theorem analyze_iff (fits : ∀ b ∈ g, b.place.steps.length < 2^64)
    (hit : Program.lookup g d m p = some s) (first : List Event) (others : List (List Event))
    (room : ((first :: others).map List.length).sum < 2^64) :
    (analyze g d m p first others).map Prod.fst = some true ↔
      s.indices ≠ [] ∧ ∀ path ∈ first :: others, emptyAt path s = true := by
  rw [analyze_exact fits hit first others room, Option.map_some, Option.some.injEq]
  exact incoming_iff

end Blood.Compiler.Own.Vacancies.Tests
