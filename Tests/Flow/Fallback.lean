import Tests.Flow.Constructed
import Blood.Compiler.Own.Flow.Program.Catch

namespace Blood.Compiler.Own.Flow.Tests
open Overlap (Key)
open Surface.Tests
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open Program (empty runtime)
open Intern (atId PathKey)
open Raw (State)

/-- Single-edge lookup with no path creation. -/
def child (d : Domains) (i : Id) (x : Key) :=
  Program.child.checked (excerpt slots 14 16) (runtime empty) 0 (d, i, x, ())

/-- Exact projection, including a miss at any intermediate step. -/
def suffix (d : Domains) (i : Id) (xs : List Key) (start : Nat) :=
  Program.extendFrom.checked (excerpt slots 24 30) (runtime empty) 0 (d, i, xs, start, ())

/-- The inner walk preserves whether all retained steps existed. -/
def collapsed (d : Domains) (i : Id) (xs : List Key) (start : Nat) :=
  calls 1 .collapseFrom (d, i, xs, start, ())

/-- Fallback with the repeated-element rule and early return on a miss. -/
def fallback (d : Domains) (i : Id) (xs : List Key) (start : Nat) :=
  Program.extendCatch.checked (excerpt slots 37 39) (runtime (calls 1)) 0 (d, i, xs, start, ())

variable {d : Domains} {i j : Id} {a : PathKey}

theorem child_exact (ok : Ready d.tree) (hit : atId d.tree.pool.cells i = some a) (x : Key) :
    child d i x = some (some j) ↔ atId d.tree.pool.cells j = some (a.child x) := by
  rw [child, Routine.checked_eq (fn := Program.child) child_source, Program.run_child,
    Option.some.injEq]
  exact ok.child hit x

theorem suffix_exact (ok : Ready d.tree) (hit : atId d.tree.pool.cells i = some a)
    (xs : List Key) (start : Nat) :
    suffix d i xs start = some (some j) ↔
      atId d.tree.pool.cells j = some (a.extend (xs.drop start)) := by
  rw [suffix, Routine.checked_eq (fn := Program.extendFrom) extendFrom_source,
    Program.run_extendFrom, Option.some.injEq]
  exact ok.follow_exact hit _

theorem collapsed_eq (ok : Ready d.tree) (good : d.tree.Accurate)
    (hit : atId d.tree.pool.cells i = some a) (xs : List Key) (start : Nat) :
    let steps := collapse (a.steps.contains Step.element) (xs.drop start)
    let dest := deepest d.tree i steps
    collapsed d i xs start =
      some (if (follow d.tree i steps).isSome then .exact dest else .prefixOnly dest) := by
  rw [collapsed, calls, Routine.checked_eq (fn := Program.collapseFrom) collapseFrom_source]
  exact Program.run_collapse _ ok good hit xs start

theorem fallback_eq (ok : Ready d.tree) (good : d.tree.Accurate)
    (hit : atId d.tree.pool.cells i = some a) (xs : List Key) (start : Nat) :
    fallback d i xs start =
      some (deepest d.tree i (collapse (a.steps.contains Step.element) (xs.drop start))) := by
  rw [fallback, Routine.checked_eq (fn := Program.extendCatch) extendCatch_source]
  have ran := collapsed_eq ok good hit xs start
  rw [Program.run_catch (calls 1) d i xs start _ ran]
  split <;> rfl

/-- Maximality is over all physical table entries, whether or not
they were individually requested when building the tree. -/
theorem fallback_longest (ok : Ready d.tree) (good : d.tree.Accurate)
    (hit : atId d.tree.pool.cells i = some a) (xs : List Key) (start : Nat) :
    let target := collapse (a.steps.contains Step.element) (xs.drop start)
    ∃ j ys, fallback d i xs start = some j ∧ ys <+: target ∧
      atId d.tree.pool.cells j = some (a.extend ys) ∧
      ∀ k zs, zs <+: target → atId d.tree.pool.cells k = some (a.extend zs) → zs <+: ys := by
  intro target
  obtain ⟨ys, valid⟩ := longest d.tree i target
  exact ⟨_, ys, fallback_eq ok good hit xs start, valid.pre, (ok.follow_exact hit _).mp valid.found,
    fun k zs pre row => valid.maximal zs k pre ((ok.follow_exact hit zs).mpr row)⟩

/-- Exact and fallback traversal coincide when the collapsed suffix
is fully represented. -/
theorem agrees_when_stored (ok : Ready d.tree) (good : d.tree.Accurate)
    (hit : atId d.tree.pool.cells i = some a) (xs : List Key) (start : Nat)
    (all : atId d.tree.pool.cells j =
      some (a.extend (collapse (a.steps.contains Step.element) (xs.drop start)))) :
    fallback d i xs start = some j := by
  obtain ⟨k, ys, run, pre, stored, upper⟩ := fallback_longest ok good hit xs start
  have same := pre.eq_of_length_le (upper _ _ (List.prefix_refl _) all).length_le
  rw [same] at stored
  rw [ok.index.unique stored all] at run
  exact run

/-- Example of a nested array followed by a field. Only repeated
Element steps disappear. The field remains in the requested target. -/
example (n : Nat) : collapse false [.element, .element, .field n] = [.element, .field n] := by
  simp [collapse, Step.element]

end Blood.Compiler.Own.Flow.Tests
