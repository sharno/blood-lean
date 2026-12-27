import Blood.Prove.Source.Print
import Blood.Prove.Source.Correct

/-! The file header and documentation are reproduced under the upstream
MIT license in bridge/upstream/LICENSE. All four functions are printed
from the executable typed syntax, including their signatures. -/
namespace Blood.Prove.Source.Sample
open Witness

private def errors : List Error :=
  [.edgeOutOfRange, .nodeOutOfRange, .brokenChain, .weightOverflow,
   .wrongDest, .boundExceeded, .emptyBoundExceeded, .cycleNotNegative,
   .cycleEmpty, .cycleNotClosed]

/-- Literal comments, namespace and enum declarations surrounding the
four executable source trees in the upstream file. -/
def rendered : String :=
  r#"/// Independent, zero-search replay checker (test oracle), its adversarial mutation and boundary
/// arithmetic tests, and deterministic solver and CFG-walk boundary regressions.
///
/// Mirrors `DiffEdge { a: u32, b: u32, c: i64 }` meaning `a - b <= c` over Z.
///
/// Trust boundary:
///   - Trusted core:
///     `witness_add_i64`, `replay_diff_witness_scoped`, and
///     `replay_neg_cycle_i64`. Zero search, zero recursion, zero heap allocation, and no
///     calls into solver helpers from `kernel.blood` or `compiler/prove/kernel/sssp.blood`.
///   - Empty reflexive witness contract: `witness.len() == 0` succeeds iff
///     `src == dst && 0 <= bound` (after checking `active_len <= edges.len()`). It
///     intentionally bypasses `node_limit` checks because `v - v = 0 <= bound` holds over Z
///     for every vertex id `v` and matches `diff_bound_with`, `facts_diff_bound`, and
///     `facts_diff_synced_q` returning `Some(0)` (and `pred_diff_bound_to_root` returning
///     `Some(lhs.offset)`) for `from == to` even when `from >= n`.
///   - Standalone test and property oracle; production solver calls do not invoke it.
namespace blood.prove;

@derive(Copy, Eq)
priv enum WitnessErr {
"# ++ String.join (errors.map (fun e => "    " ++ errorName e ++ "\n")) ++
  r#"}

@derive(Copy, Eq)
priv enum WitnessVerdict {
    Valid { sum: i64, steps: u64 }
    Reject { err: WitnessErr, at: u64 }
}

// ---------- Trusted Checker Core (independent of kernel/sssp helpers) ----------

"# ++ Function.add.render ++
  r#"
/// Independently verify `src - dst <= bound` over `edges[0..active_len]` (each edge
/// `a - b <= c`), enforcing every traversed endpoint lies in `0..node_limit`.
/// Empty witnesses (`witness.len() == 0`) succeed iff `src == dst && 0 <= bound` and
/// intentionally bypass `node_limit` checks (see module doc).
"# ++ Function.path.render ++
  r#"
/// Verify a closed directed negative-cycle contradiction witness `[e_0, ..., e_{k-1}]`
/// (`k >= 1`) over `edges[0..active_len]` with all endpoints in `0..node_limit` and checked
/// `i64` sum `<= -1` (proving `0 <= -1`, hence the active constraints are unsatisfiable).
"# ++ Function.cycle.render ++
  r#"
/// Boolean wrapper over `replay_diff_witness_scoped` with `node_limit = std.u64.MAX`.
"# ++ Function.check.render

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
/-- The first 149 lines of the upstream test oracle, before the test cases. -/
theorem exact_oracle :
    rendered = include_str "../bridge/upstream/witness.blood" := by decide +kernel

-- Variable resolution must not skip a nearer incompatible declaration.
example : (resolve "i" Ty.u64 [("i", .u32), ("i", .u64)]).isSome = false := by decide
example : (resolve "i" Ty.u64 [("i", .u32)]).isSome = false := by decide

-- An unlinked call is stuck. A linked call can return an ordinary
-- source-level error without ever evaluating an invalid vector access.
example : checkBody.eval empty ([], 0, 1, 1, 0, [], ()) = none := by decide
example : checkBody.eval linked ([], 0, 1, 1, 0, [], ()) = some true := by decide
example : cycleBody.eval linked ([], 0, 3, [0], ()) = some (.reject .edgeOutOfRange 0) :=
  by decide
example : cycleBody.eval linked ([⟨1, 0, -2⟩, ⟨0, 1, 1⟩], 2, 2, [0, 1], ()) =
    some (.valid (-1) 2) := by decide
example : cycleBody.eval linked ([⟨1, 0, 1⟩, ⟨0, 1, -1⟩], 2, 2, [0, 1], ()) =
    some (.reject .cycleNotNegative 2) := by decide
example : linked.replayPath [⟨1, 0, Int64.minValue⟩, ⟨0, 1, -1⟩] 2 2 1 1 0 [0, 1] =
    some (.reject .weightOverflow 1) := by decide

end Blood.Prove.Source.Sample
