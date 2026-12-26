import Blood.Compiler.Infer.Unify.Nominal.Bounds
import Blood.Compiler.Infer.Unify.Nominal.Walk

namespace Blood.Compiler.Infer.Tests.Signatures
open Unify.Nominal
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- The four declarations come from compiler/ir/sig.blood. -/
def countText := include_str "../../../bridge/upstream/sig_count.blood"

/-- Guard logical lengths and physical row and column indices. -/
def hopText := include_str "../../../bridge/upstream/sig_hop.blood"

/-- Follow the remaining components and validate the last row. -/
def walkText := include_str "../../../bridge/upstream/sig_walk.blood"

/-- Handle the root slot before walking the tail. -/
def lookupText := include_str "../../../bridge/upstream/row_at.blood"

theorem count_source : sigCount.reader countText = some sigCount.erase := by decide +kernel
theorem hop_source : sigHop.reader hopText = some sigHop.erase := by decide +kernel
theorem walk_source : Surface.parse walkText = some sigWalk.erase := by decide +kernel
theorem lookup_source : lookup.reader lookupText = some lookup.erase := by decide +kernel

/-- Both leaf functions are independent of every supplied import. -/
def leaves : Library where
  count s := sigCount.checked countText (meaning imports) (s, ())
  hop s r j := sigHop.checked hopText (meaning imports) (s, r, j, ())
  walk := imports.walk

theorem leaves_eq : leaves = imports := by
  have c : (fun s => sigCount.checked countText (meaning imports) (s, ())) = imports.count := by
    funext s
    rw [Function.checked_eq count_source, count_eq]
    rfl
  have h : (fun s r j => sigHop.checked hopText (meaning imports) (s, r, j, ())) = imports.hop := by
    funext s r j
    rw [Function.checked_eq hop_source, hop_eq]
    rfl
  rw [leaves, c, h]

/-- The source range calls the two checked leaves. -/
def linked : Library where
  count := leaves.count
  hop := leaves.hop
  walk s start p skip := sigWalk.checked walkText (runtime leaves) 0 (s, start, p, skip, ())

theorem linked_eq : linked = imports := by
  have w : (fun s start p skip =>
      sigWalk.checked walkText (runtime leaves) 0 (s, start, p, skip, ())) = imports.walk := by
    funext s start p skip
    rw [Routine.checked_eq walk_source, leaves_eq, walk_eq]
    rfl
  rw [linked, w, leaves_eq]

/-- Resolve a path entirely through the four checked declarations. -/
def row (s : Unify.Nominal.Table) (p : Types.Path) : Option (Option Nat) :=
  lookup.checked lookupText (meaning linked) (s, p, ())

theorem row_eq (s : Unify.Nominal.Table) (p : Types.Path) : row s p = some (s.lookup p) := by
  rw [row, Function.checked_eq lookup_source, linked_eq, lookup_eq]

theorem row_import (s : Unify.Nominal.Table) (p : Types.Path) : row s p = some (Unify.rowAt s.lookup p) := by
  rw [row_eq, Unify.Nominal.Table.lookup_eq]

/-- A successful execution identifies the root and a route with all
intermediate and final rows in bounds. The converse prevents spurious rejections. -/
theorem row_iff (s : Unify.Nominal.Table) (i : Nat) (js : List Nat) (out : Nat) :
    row s ⟨i :: js, false⟩ = some (some out) ↔
      ∃ r, s.slot[i]? = some r ∧ s.Route r js out := by
  simp [row_eq, Unify.Nominal.Table.lookup, Option.bind_eq_some_iff, Unify.Nominal.Table.route_iff]

private def table : Unify.Nominal.Table := ⟨1, 3, [0, 1, 5],
  [[some 1, some 2], [some 2, some 4], []], [1, 2, 0]⟩

/-- Padding is hidden, the mapping overrides owned length, and the
last row must be valid even if no further hop would observe it. -/
example :
    table.lookup ⟨[0, 0, 0], false⟩ = some 2 ∧
    table.lookup ⟨[0, 1], false⟩ = none ∧
    table.lookup ⟨[1, 1], false⟩ = none ∧
    table.lookup ⟨[2], false⟩ = none ∧
    table.lookup ⟨[0], true⟩ = none ∧
    table.lookup ⟨[], false⟩ = none ∧
    ({ table with lengths := [] } : Unify.Nominal.Table).lookup ⟨[0, 1], false⟩ = some 2 := by decide +kernel

end Blood.Compiler.Infer.Tests.Signatures
