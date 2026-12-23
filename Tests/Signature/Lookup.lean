import Blood.Compiler.Signature.Search.Accumulate
import Tests.Signature

namespace Blood.Compiler.Signature.Tests.Lookup
open Search

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def base : ParamPath := ⟨0, []⟩
private def left : ParamPath := ⟨0, [.field 0, .deref]⟩
private def deep : ParamPath := ⟨0, [.field 1, .field 0, .deref]⟩
private def query : ParamPath := ⟨0, [.field 1, .field 1]⟩
private def next : ParamPath := ⟨0, [.field 1, .element, .field 1]⟩
private def row := [base, left, deep]

-- Looking at the immediate predecessor alone gives the wrong answer.
-- The first retry finds a different predecessor and then the root.
example : lower row query = some 3 := by decide +kernel
example : ¬ Covers deep query := by decide +kernel
example : round row query 2 3 = some (.retry 1 2) := by decide +kernel
example : round row query 1 2 = some (.done true) := by decide +kernel
example : loop row query 1 2 3 = none := by decide +kernel
example : loop row query 2 2 3 = some true := by decide +kernel
example : contains row query = some false := by decide +kernel
example : subsumed .through row query = some true := by decide +kernel
example : subsumed .through row next = some false := by decide +kernel
example : subsumed .through row ⟨1, []⟩ = some false := by decide +kernel

-- Inserting the root removes only descendants reached without a handle.
example : note .through [left, deep, query] base = some row := by decide +kernel
example : note .plain [left, deep, query] base = some [base] := by decide +kernel
example : accumulate .through [] [deep, query, deep, left, base] = some row := by decide +kernel
example : accumulate .plain [] [deep, query, deep, left, base] = some [base] := by decide +kernel
example : midpoint (2^64 - 4) (2^64 - 1) = 2^64 - 3 := by decide +kernel

/-- Rebuild the exported summaries in reverse order by insertion. -/
def replay (b : Body) (k : Effect) : Bool :=
  (b.table k).all fun entries =>
    decide (accumulate (mode k) [] entries.reverse = some entries)

/-- Comparing every supplied path to the optimized binary search does
not require knowing the order in which the compiler discovered them. -/
theorem reversed : graphs.all (fun b => replay b .read && replay b .change) = true := by
  decide +kernel

private theorem widths : graphs.all (fun b =>
    (b.reads ++ b.changes).all fun ps => decide (ps.length < 2^64)) = true := by
  decide +kernel

/-- All compiler-exported effect rows fit in the index type. -/
theorem row_bound {b : Body} (mem : b ∈ graphs) {k : Effect}
    {xs : List ParamPath} (row : xs ∈ b.table k) : xs.length < 2^64 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp widths b mem) xs (by
    cases k
    · exact List.mem_append_left _ row
    · exact List.mem_append_right _ row))

/-- Every possible new key on every argument row of these graphs,
including missing keys and queries at the right end. -/
theorem all_queries {b : Body} (mem : b ∈ graphs) {k : Effect}
    {xs : List ParamPath} (row : xs ∈ b.table k) (p : ParamPath) :
    contains xs p = some (decide (p ∈ xs)) ∧
    subsumed (mode k) xs p = some (decide (Includes (mode k) xs p)) ∧
    note (mode k) xs p = some (Compact.normalize (mode k) (xs ++ [p])).kept := by
  have valid := (summaries mem k).1 xs row
  have bound := row_bound mem row
  exact ⟨contains_exact valid.sorted bound p, exact_search valid bound p, note_exact valid bound p⟩

end Blood.Compiler.Signature.Tests.Lookup
