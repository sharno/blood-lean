# Blood in Lean

This project formalizes parts of [Blood's ownership rules 2–5, 8–9, 11 and 16](https://github.com/anomalyco/blood/blob/v0.0.24/docs/features/ownership-spec.md).
The view checker protects the original borrowed value through its last use.
The move checker requires a whole mutable input and no abandoned linear
temporaries on every structured exit.
The [combined checker](#ownership-at-every-instruction) checks loans,
linear ownership, effects and cleanup along the same execution.
The [binary reader](#reading-linked-bir) also checks a fragment of
serialized BIR directly in Lean. For ten scalar exports it connects
the [actual linked bytes](#checking-optimized-bir) to the source,
ownership graph and emitted LLVM. For 34 [ownership examples](#ownership-from-linked-bir)
it reconstructs the operations from those bytes and checks ownership,
lender lifetimes, replacement and destruction on every path.

## Compiler target

This checkout tracks one published Blood release at a time. The active
target is [v0.0.24](https://github.com/anomalyco/blood/releases/tag/v0.0.24)
at `41b020de0f8213cccfbd1d538d937ca0eb4b9c1a`, with **BIR 31**.
The pin stays fixed between release upgrades. The previous
[BIR 30 snapshot](https://github.com/sharno/blood-lean/tree/compiler-05c5a1ce-bir30)
keeps its compiler excerpts, decoder and fixtures together in Git history.

## Try it

With [Elan](https://github.com/leanprover/elan) on your PATH, the repository
selects the Lean version in `lean-toolchain`. There are no package dependencies.

```sh
lake build
lake test
lake lint Blood Tests
lake env leanchecker --verbose Blood Tests
```

For a full kernel replay including imported definitions, run
`lake env leanchecker --fresh Tests`. The model only needs Lean's default imports.
The [source tests](Tests/Kernel/Trees.lean) also use Lean's bundled elaborator
to quote candidate syntax trees and construct reflexivity proofs. The kernel
checks the trees against the parser and checks each proof.

For an [independent check](bridge/README.md#independent-proof-check) of every
theorem, including private and generated lemmas, run the following with
Go 1.24 or later. It runs the commands above, audits axiom dependencies
and checks the exported proofs with the bundled `nanoda` kernel.

```sh
go run ./bridge/certify proofs
```

To [certify the pinned release](bridge/README.md#certifying-a-blood-build),
run `go run ./bridge/certify release` with a local Blood repository,
the release's bootstrap compiler and a new evidence directory. The command
checks the tag, commit and [selected source text](bridge/certify/sources.tsv)
before rebuilding the Lean package and Blood. It compares native answers,
proves properties of the observed ownership graphs, BIR and LLVM, then
submits the new proofs to the independent kernel.

Open [Tests.lean](Tests.lean) to change the examples. With a live view of
`game.name`, a call to `advance(mut game)` can write `game.score`. If the
callee instead writes `game.name`, two different checks can reject the call.

| Body writes | Claimed writes | Result |
|---|---|---|
| `score` | `score` | Accepted |
| `name` | `score` | Invalid summary |
| `name` | `name` | Valid summary, live view conflict |
| `score` | Entire record | Valid but too broad to allow this call |

## Returned views

Suppose a function returns the result of `pick(b.name, a.name)`. Either
argument can win. With `game` and `other` as inputs, the caller must protect
both `game.name` and `other.name`. The original argument order matters when
substituting paths, even if some arguments are unused.

| Caller actions, in order | Verdict |
|---|---|
| Update `game.score`, read the result | Accept |
| Read, replace `other.name`, read again | Reject |
| End the scope of `game`, read the result | Reject |
| Read, end the scope of `game`, replace `other.name` | Accept |

The callee has a separate obligation. It cannot return its own local,
including by passing it through an identity function. Passing a local
to a helper that returns only another argument is fine.

## How the proof works

1. [Model](Blood/Model.lean) describes assignments, sequences, nondeterministic
   branches and calls on nested records. Execution enters actual function
   bodies and records each write as an absolute field path.
2. [Checker](Blood/Checker.lean) takes a proposed list of writes per function.
   A claim for a record covers every field below it. The checker examines
   every body once, using the claims at calls and prefixing them with the
   receiver path. A live view conflicts with a write to itself, an ancestor
   or a descendant.
3. [Soundness](Blood/Soundness.lean) proves `summary_sound` by induction on
   execution steps. Each step's writes and the remaining work stay within
   the previous bounds. This also covers mutually recursive functions that
   never return. `no_conflicting_write` applies the caller's overlap check.
4. [Memory](Blood/Memory.lean) models the root as a tree of records and
   scalar leaves. `view_preserved` proves that reading the protected path
   gives the same result after any sequence of replacements matching the trace.
5. [Provenance](Blood/Provenance.lean) distinguishes formal parameters from
   frame-local storage. `origin_sound` proves by induction on a returning
   execution that the actual address comes from a declared input and field
   path. `no_frame_escape` shows the address survives popping the call stack.
6. [Lifetime](Blood/Lifetime.lean) scans a caller's actions backwards. It
   treats a scope exit as a write to the entire binding and ignores changes
   after the final read. The operational semantics can observe a missing
   value. `lifetime_safe` proves every observation from a checked call and
   schedule is instead `some v`, where `v` is the original borrowed value.

## Moves and temporary holes

[Moves](Blood/Moves.lean) models a mutable input as a tree of named pairs
and linear leaves. Taking a subtree transfers it to a stack of owned values
and leaves a hole with the original shape. The checker permits a read of
an unaffected sibling. It rejects a read of the parent, another take from
the hole or a fill of an occupied field. After moving the whole parent,
only the parent itself can be filled.

[MoveSafety](Blood/MoveSafety.lean) proves that erasing resource identities
commutes with each step. The checker explores both sides of a branch with
identities erased. The theorem `moves_safe` shows that every concrete branch
sequence runs without getting stuck and reaches a clean return or typed failure.

[Linearity](Blood/Linearity.lean) tracks identities through moves. The theorem
`step_preserves` proves that each operation preserves the input layout, keeps
the same multiset of resources and can only extend the consumption log.
`linear_exit` proves that, starting with distinct identities, each appears
exactly once in the restored input or the log. Consumption includes giving
a resource to another owner, such as returning it from the function.

[BorrowedMoves](Blood/BorrowedMoves.lean) connects returned views to linear
transfers. `borrowed_moves_safe` covers a block between a return and a later
read. It proves that every branch exits cleanly and each intermediate state
still exposes the original borrowed value. Taking `a` can leave a hole while
`b` is borrowed. Taking `b` and immediately putting it back is rejected
because the view would be invalid between the two operations.

## Loops and joins

[Graph](Blood/Graph.lean) defines an independent small-step semantics. A
certificate lists possible abstract states before each instruction. Validation
checks that the entry is present, every transition succeeds and both successors
of every branch are covered. Theorems `preservation` and `progress` hold at
every reachable state, including after arbitrarily many trips around a loop.

[Cycles](Blood/Cycles.lean) applies this to moves. `cycles_safe` also proves
resource conservation at every step. `cycles_linear` gives the exact accounting
result on either structured exit. An explicit trap ends execution without a
cleanup obligation. Divergence is possible. The optional certificate generator
uses a work budget that limits search only. It returns no proof on exhaustion.
See [the loop tests](Tests/Cycles.lean) for a missing back edge, a join with
two incoming layouts and a read before a field has been replaced.

[LiveGraph](Blood/LiveGraph.lean) checks liveness over the same graph. Each
incoming holder has its own uses and alternative lender paths. Uses happen
before the instruction at a label. A write must preserve any loan needed by
a successor. `returned_in_loop` proves that each use of a helper's result sees
the original value. A read that looks like the last one in the source can
happen again on the next iteration. [Tests](Tests/LiveGraph.lean) cover this
case and a write on a disjoint branch.

## Blood's arithmetic proof checker

The [BIR verifier](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/prove/README.md)
can replay a witness for a difference bound without repeating the search.
[Replay](Blood/Prove/Witness/Replay.lean) models the four functions in
[Blood's replay test oracle](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/prove/witness_tests.blood#L1-L149).
For example, `a - b ≤ 2`, `b - c ≤ 3`, `c - d ≤ -1` imply `a - d ≤ 4`.
Each witness entry picks one active constraint by index.

- [`checkedAdd_eq`](Blood/Prove/Checked.lean) proves that the sign test
  after a wrapping i64 addition accepts exactly representable sums.
- [`replay_valid`](Blood/Prove/Witness/Exact.lean) characterizes acceptance
  in both directions for an arbitrary supplied witness, including the
  exact sum, path length, active prefix and every intermediate range
  check. Empty witnesses allow reflexivity outside the vertex limit.
- [`replay_sound` and `check_sound`](Blood/Prove/Witness/Sound.lean)
  prove the requested inequality for **every** integer assignment satisfying
  the active constraints. `cycle_unsatisfiable` proves there is no such
  assignment when a negative cycle passes replay.

### Signed guards

The [signed model](Blood/Prove/Signed/Basic.lean) checks subtraction
and saturating addition, alongside the original checked addition.
[`checkedMul_exact`](Blood/Prove/Signed/Multiply.lean) proves that the
wrapped product and division test returns the exact mathematical product
if and only if it fits in i64. The proof handles both orders of multiplying
the minimum by negative one. [Directed division](Blood/Prove/Signed/Divide.lean)
computes floor and ceiling for all positive divisors. Neither final
correction can overflow.

[Offsets](Blood/Prove/Witness/Offsets.lean) connects a comparison such
as `x + 1 < y + 3` to its inclusive edge `x - y ≤ 1`. It computes the
[exact difference](Blood/Prove/Witness/Delta.lean), including the strict
adjustment, before checking whether the final edge fits in an `i64`. A successful witness
between representable goals and premises implies the original comparison.
A negative cycle proves inconsistency even if some unrepresentable guards
were dropped.
[Lean](Tests/Signed.lean) and [Blood](bridge/signed_tests.blood) tests cover
boundary values, including a strict adjustment that brings an oversized
difference back into range.

### Reading the verifier source

The [surface parser](Blood/Surface/Parse.lean) recognizes first-order
function bodies with local bindings, conditionals, simple early returns,
method calls, records, indexing, option unpacking and match arms.
The [numeric](Tests/Control.lean) and [graph](Tests/SurfaceGraph.lean)
tests cover all 48 top-level functions and both comparison methods in the
pinned [`kernel.blood`](bridge/upstream/kernel.blood). The graph routines
use mutable parameters, vector comprehensions, ranges and while loops.
[`all_located`](Tests/Kernel/Inventory.lean) lexes every line of that
file and checks all 50 names and matching opening and closing lines.
[`complete`](Tests/Kernel/Coverage.lean) connects the inventory to the
texts supplied to the numeric library and to both graph programs.
This counts executable definitions. The type declarations, constants
and imports are modeled separately.
[Operator tests](Tests/Surface.lean) reproduce the compiler's
[`pratt_binop_info`](bridge/upstream/grammar.blood) definition using
the Lean precedence table. A newline can separate an expression from a
parenthesized term that would otherwise be read as a call.

This is a reader for the selected syntax. Parsing can fail on other
declarations, including unsupported tokens and inputs exceeding its
nesting limit. The parser on its own makes no claim about typing, legal
patterns, primitive behavior or agreement with Blood's complete parser.

[Numeric elaboration](Blood/Prove/Numeric/Elab.lean) interprets this
syntax in the fixed namespace of the verifier. It resolves local names,
parameter and result types, width-specific operations, and earlier
function definitions. The [frame type](Blood/Prove/Numeric/Types.lean)
fixes the runtime type of every slot. A source `Option.None` is a normal
result, distinct from a primitive operation failing to return. Both arms
of a conditional must type-check. Only the selected arm executes.
[`covered`](Blood/Prove/Numeric/Dispatch.lean) proves that accepted enum
dispatch tables, including pairs of enums, have a branch for every key.

[`Kernel.exact_library`](Tests/Kernel/All.lean) proves that linking
the 25 selected declarations in file order, starting with an empty
environment, yields their mathematical implementations. `Kernel.returns`
proves every call to any of those signatures returns a typed value on
all input frames. The [loader](Blood/Prove/Numeric/Execute.lean) proves
name uniqueness for any successfully built library. A general
[locality theorem](Blood/Prove/Numeric/Elab.lean) lets us combine the
proofs by checking the direct callees of each definition. These results
cover the selected source semantics. Other functions in the file,
compiler optimizations and the emitted machine code require separate proofs.

For nine signed declarations, [`exact_library`](Tests/Kernel/Edge.lean)
proves equality between the linked code read from the file and the
mathematical model implementations. All callees are earlier entries
from the same source selection. The proof covers `sat_add_i`, `sub_wraps`,
`add_i64`, `sub_i64`, `mul_i64`, `floor_div_pos`, `ceil_div_pos`,
`exact_delta` and `edge_weight`. The separate `bias_link` and `unbias_link`
proofs connect the ordered-word conversions used by interval tightening.
The [execution theorems](Tests/Kernel/Checked.lean) state
the arithmetic results directly for [source execution](Blood/Prove/Numeric/Execute.lean).
They use the selected source semantics, including the specified integer
primitives. They do not assume a successful compiler run.

The [unsigned library](Tests/Kernel/Intervals.lean) proves eight more
source functions. They cover comparison reversal, saturating addition
and subtraction, intersection, hull, comparison bounds, arithmetic,
and division and remainder. `transfer` and `quotient_or_remainder`
include inverted inputs, both policies and the full word range.
An inner `none` represents an explicit rejection by the source. The
proofs rule out a failure of the evaluator, including overflow while
testing a bound. They also check that converting the result back to
machine words preserves both endpoints.

The [width theorems](Tests/Kernel/Limits.lean) cover the other six
declarations. The signed and unsigned bounds include all 256 width
codes. The power-of-two test accepts two and larger powers of two.
The two shift functions add a signed offset and clamp to the stamped
width. The proof includes translating an unsigned endpoint by the
most negative signed word, whose magnitude cannot fit in an `i64`.

[`span_linked`](Tests/Kernel/Patterns.lean) adds eleven declarations
to this environment. [Checked syntax trees](Tests/Kernel/Trees.lean)
avoid recomputing the parser in every proof.
The [pattern checker](Blood/Prove/Numeric/Pattern.lean) pairs each
constructor test with a typed payload extractor. Each match introduces
bindings only for its own branch. [`no_miss`](Blood/Prove/Numeric/Match.lean)
proves that every possible input to an accepted payload match can select
an arm even if every guard is false. An error evaluating a guard stops
execution. It cannot cause a fallthrough into a later arm.

[`Control.Tests.linked`](Tests/Control.lean) checks the complete numeric
manifest of 46 functions and three imports from `kernel/propagate.blood`,
[one signed product](bridge/upstream/signed_mul_span.blood) and
[two unsigned arithmetic helpers](bridge/upstream/affine.blood).
[`Scales.exact_library`](Tests/Kernel/ScaleFacts.lean)
proves that loading these definitions from source produces the stated
implementations. [`Scales.sound`](Tests/Kernel/ScaleFacts.lean) proves
that every entry point finishes without a primitive trap and returns
a valid value for every valid typed input. The separate arithmetic
theorems below specify what the results mean. The two graph functions
have a separate interpreter for mutable scratch storage and vectors.

The [block interpreter](Blood/Prove/Numeric/Control/Build.lean) supports
local assignments, pattern bindings and returns inside initializers.
[`Cell`](Blood/Prove/Numeric/Control/Cell.lean) proves that writes go to the
nearest matching local, that reads observe the update and that a write
leaves other names alone. The [continuation semantics](Blood/Prove/Numeric/Control/Action.lean)
keeps normal exit separate from early return. [Match coverage](Blood/Prove/Numeric/Control/Choice.lean)
and short-circuit tests account for the scopes of pattern variables.
This is a value semantics for numeric routines. The ownership checker
for the full language imposes additional restrictions on assignments.

[Boolean expressions with mutable arguments](Blood/Prove/Source/Typed/Control/Query.lean)
keep the state returned by an evaluated test, even if the test returns
false. Pattern bindings live through the dependent operand of a
conjunction. A failed match short-circuits it. `all_range` relates the
first-failure traversal to the ordinary range interpreter, including
the final state, empty ranges and failures to execute a call. The
[control tests](Tests/Infer/Unify/Queries.lean) distinguish a negative
answer from an unavailable call.

### Checking the verifier's source

[`exact_oracle`](Tests/WitnessSource.lean) checks all 5,120 bytes of the
[pinned excerpt](bridge/upstream/witness.blood) from `witness_tests.blood`.
The function signatures and statements come from the [typed trees](Blood/Prove/Source/Program.lean)
used for execution. Comments and the surrounding declarations are fixed.

[Simulation](Blood/Prove/Source/Simulation.lean) proves that interpreting
all four bodies produces the model answers on arbitrary inputs, including
every rejection and diagnostic offset. For the loop, the source retains
the entire vector. The model consumes a suffix. The inductive relation
connects the current index, remaining length, vertex and weight. In
particular, every vector lookup actually evaluated is in bounds.

[Source correctness](Blood/Prove/Source/Correct.lean) links the calls and
proves the inequality and contradiction results directly for executions
of these trees. It proves that word and natural loop counters agree up to
any representable endpoint. A result position never exceeds the witness
length. [Tests](Tests/Witness.lean) exercise all ten diagnostics, both signed
boundaries and an inactive edge that would otherwise close a negative cycle.

This uses a typed source semantics with immutable input vectors, explicit
local assignments, early returns and short-circuit conditions. It assumes
the specified primitive and vector operations, name resolution and parse
of these four functions. The byte equality checks the printer on these
trees. It does not prove Blood's parser or compiled executable correct.
The release defines these functions in its tests. This result covers the
test oracle. Search, caching and the choice of active facts in the compiler
remain separate obligations.

### Unsigned interval analysis and guard removal

[The interval model](Blood/Prove/Interval/Lattice.lean) follows the
unsigned transfers in [Blood's numeric kernel](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/prove/kernel.blood#L82-L183).
Intersection is exact and join gives the least enclosing interval for
nonempty inputs. `compare_exact` characterizes every supported comparison
by existence of a matching right operand. Disequality needs separate
handling because no single interval need describe the result.

[Arithmetic](Blood/Prove/Interval/Transfer.lean) distinguishes two policies.
For addition, subtraction and multiplication on nonempty intervals,
`strict_exact` proves that the strict test succeeds exactly when every
input pair fits. `strict_least` proves the output is the tightest interval.
The saturating policy covers every returning execution but can also give
a range when every execution traps. [Division](Blood/Prove/Interval/Division.lean)
keeps the quotient and remainder rules separate. In particular, a
remainder interval says nothing about the absence of zero divisors.

[The guard theorems](Blood/Prove/Interval/Guards.lean) connect the range
checks to the concrete graph and LLVM interpreters. Under their input
facts, a removed overflow, zero-divisor or excessive-shift check leaves
the same defined result. [Tests](Tests/Interval.lean) include the cases
where a range alone would give insufficient evidence. [`strict_transfer`](Tests/Kernel/Intervals.lean)
connects this criterion to the source computation on word inputs.
Establishing the incoming facts at each program point in the full
compiler remains a separate task.

### Width-tagged spans

[The range model](Blood/Prove/Stamped/Domain.lean) represents signed
and unsigned endpoints in mathematical integers and retains each
span's width. Its invariant requires ordered, representable endpoints.
Floating spans keep their opaque endpoint bits and NaN flag.

[`shift_exact`](Blood/Prove/Stamped/Shift.lean) proves that translation
of a valid integer span succeeds exactly when every translated value
fits. The output has the exact endpoints. On rejection, `shift_failure`
identifies at least one endpoint outside the format. A zero offset also
preserves either kind of floating span. [Boundary tests](Tests/Stamped.lean)
cover the exceptional cases at the minimum signed offset and width zero.
[The implementation proof](Tests/Kernel/Tagged.lean) connects this
[model](Blood/Prove/Stamped/Move.lean) to four parsed functions.
[The linked library](Tests/Kernel/Translation.lean) contains 29
procedures proved total for all typed inputs. The endpoint claims
specifically require a valid integer span. No ordering assumption is
needed to execute the guard arithmetic without a primitive failure.

[`Transfers.sound`](Tests/Kernel/Transfers.lean) adds four more definitions.
It covers all 33 entry points under the [span invariant](Blood/Prove/Numeric/Contract.lean).
If the inputs contain valid integer spans, execution produces a result
and every integer span in the result is valid. The endpoint order matters
for the high-product check in [positive scaling](Blood/Prove/Stamped/Scale.lean).
The proof also characterizes [reflection](Blood/Prove/Stamped/Reflect.lean)
by a constant, including the additional requirement that the constant fit
an unsigned input's width. [Join](Blood/Prove/Stamped/Join.lean) preserves
the wider width within a sign family and gives the least enclosing range.
[Point extraction](Blood/Prove/Stamped/Point.lean) succeeds precisely on
singletons representable as signed 64-bit constants.

[`Verdicts.sound`](Tests/Kernel/Verdicts.lean) extends this result to
36 functions, including the parsed [disequality](Tests/Kernel/Disequality.lean)
and [overflow tests](Tests/Kernel/Wrap.lean). For a constant of the same
format, [exclusion](Blood/Prove/Stamped/Exclude.lean) returns a conflict
exactly when no value survives. Otherwise its result is the smallest
interval covering all survivors. An excluded interior value stays inside
that interval.

For [addition and subtraction](Blood/Prove/Stamped/Wrap.lean), `Holds`
guarantees that the result fits and `Breaks` guarantees that it does
not. `Unshown` gives no guarantee. The unsigned subtraction test can
use a separate proof that the subtrahend is no larger than the minuend.
[`subtraction_checked`](Tests/Kernel/Verdicts.lean) supplies this fact by
[replaying a chain of guards](Blood/Prove/Stamped/Order.lean) on variables
with signed offsets. It assumes the guards hold at the program point.
Blood's complete [order search](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/prove/domain/queries.blood#L954-L964)
also uses other facts. Its implementation remains outside this theorem.

[`Products.sound`](Tests/Kernel/Multiply.lean) covers 38 functions. It
includes the signed helper and the parsed multiplication guard. For an
ordered pair of intervals and a width in 1 through 64, [the helper](Tests/Kernel/SignedSpan.lean)
accepts exactly when every product fits. [The four corners](Blood/Prove/Stamped/Corners.lean)
give the tightest possible interval, including for ranges crossing zero.
[`multiply`](Tests/Kernel/Multiply.lean) proves the guarantee for each
verdict, including the short-circuit division paths for unsigned and
nonnegative signed values.

[`Clamps.solves`](Tests/Kernel/OffsetFacts.lean) checks `tighten_spans`
and extends the library to 40 functions. For a valid comparison of
integer ranges with signed offsets, the solver preserves every feasible
pair. [Every changed interval](Blood/Prove/Stamped/Cut.lean) is nonempty,
strictly smaller and has the original width and sign. A reported conflict
rules out all pairs. The [exact conflict theorem](Tests/Kernel/OffsetFacts.lean)
uses [ordered endpoints](Blood/Prove/Stamped/Ordered.lean) even when the
difference is too wide for a signed edge. With singleton zero inputs and
offsets `i64.MAX` and `-1`, both strict and inclusive comparisons report
a conflict. [Lean](Tests/Constraints.lean) and [Blood](bridge/constraints_tests.blood)
cover this regression from [Blood #1751](https://github.com/anomalyco/blood/issues/1751).

[`Scales.signed_forward` and `signed_backward`](Tests/Kernel/ScaleReverse.lean)
extend the closed proof to 46 functions. They prove that both signed
forms of a scaled inequality preserve every feasible pair and only
return strictly smaller valid replacements. The [forward calculation](Blood/Prove/Stamped/ForwardSigned.lean)
divides a widened sum before converting back to a signed word.
The [reverse calculation](Blood/Prove/Stamped/ReverseSigned.lean)
compares against the high endpoint before converting. Rounding up
can require exactly `2^63`, which cannot be represented as an `i64`.

[`Scales.solves`](Tests/Kernel/ScaleFacts.lean) proves the property for
the dispatcher `tighten_scaled` on every pair of valid spans and all
signed coefficients and offsets. It includes the order of the two
results after the reverse call. [Quotients and remainders](Blood/Prove/Stamped/SplitQuotient.lean)
handle unsigned sums needing a 65th bit. Lean checks that each
intermediate fits and both rounding directions agree with division
over unbounded integers.

At `a = 2^63`, the constraint `2*a - b ≤ 1` forces an unsigned 64-bit
`b` to equal `u64.MAX`. The [wide product](Blood/Prove/Stamped/Affine.lean)
keeps the high word until the offset has been applied.
[`recovered_lower` and `recovered_upper`](Tests/Kernel/ScaleFacts.lean)
verify the resulting bounds in both directions. [Native tests](bridge/constraints_tests.blood)
cover the cases reported in [Blood #1784](https://github.com/anomalyco/blood/issues/1784).

### Ordering control-flow blocks

[`sorted`](Tests/BlockOrder.lean) matches the two methods in the
`RankedBlock` implementation of `Ord` and the complete body of
[`sort_rpo`](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/prove/kernel.blood#L37-L54).
The [typed program](Blood/Prove/Blocks/Order.lean) returns a sorted
permutation and leaves both parameters unchanged whenever the rank
table covers every input id. Filtering by any one rank gives exactly
the original subsequence, including duplicate ids. The proof covers
the empty, single-item and two-item shortcuts separately.

For larger inputs the proof relies on the documented stable behavior
of [`std.Vec.sort`](https://github.com/anomalyco/blood/blob/v0.0.24/std/vec.blood#L536-L543).
[`byRank_library`](Blood/Prove/Blocks/Contract.lean) instantiates the
contract with Lean's merge sort. [`independent`](Blood/Prove/Blocks/Unique.lean)
proves every implementation satisfying that contract gives the same
result. The standard library sorting algorithm remains outside the
proof. [Blood tests](bridge/graphs_tests.blood) include a 513-element
vector with ties across three ranks.

### Backward traversal

[`reachability`](Tests/BlockSource.lean) checks
[`dom_between_with`](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/prove/kernel.blood#L7-L32)
against its complete typed body. For any well-formed predecessor table
and ready stamp buffer it returns exactly the vertices with nonempty
paths to the target. Each backward step excludes the stop vertex. A cycle
can include the target itself. A missing target gives an empty result.
The output has no duplicates and the stack is empty. Testing any slot
against the returned mark gives exactly the same membership answer.

[`run_eq`](Blood/Prove/Blocks/Execute.lean) connects the source interpreter
to the work list, including failures. [`cost`](Blood/Prove/Blocks/Finish.lean)
proves the number of successful pops is exactly the output length, at most
the vertex count. This measures iterations of the outer loop only.
[`reserve_fresh`](Blood/Prove/Blocks/Reserve.lean) proves a model of
[`StampBuf.alloc`](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/bir/scratch.blood#L58-L86)
for a one-mark request, including capacity growth, reuse and epoch reset.
Its implementation and the vector and buffer primitives are modeled
separately from the checked traversal body. The postcondition permits
reuse on another graph. The [Blood tests](bridge/graphs_tests.blood)
exercise repeated edges, old vector contents and stamp rollover.

## Checking compiler output

The [bridge](bridge/README.md) exports checked graphs from a pinned Blood
compiler. [CompilerEffects](Tests/CompilerEffects.lean) checks the real read
and change summaries on 50 example functions, including a swap of linear
fields and a loop. It also tests deliberately altered claims.

[Effects](Blood/Compiler/Effects.lean) scans every instruction, including
unreachable blocks. `effect_covered` proves that each direct parameter
access is covered when the caller substitutes actual argument paths.
`exported_view_preserved` then protects disjoint caller storage across any
sequence of these direct writes. This result covers fields and indexed
elements. It assumes the supplied graph and uses the tree memory model.

[Indices](Blood/Compiler/Indices.lean) proves that an index register is
initialized at the point of use. Separate slots stay disjoint under any
runtime indices, even across visits to a block. The caller protects the
parent collection at a wildcard. Element reads copy a scalar or forward a
shared view. Element writes require scalars. Two reads of a shared
scalar or handle may name the same element. `shared_index_value` proves
that no ownership right is duplicated in the initial store.
`overlapping_reads` proves that every access to the
parent must then be a read. [Tests](Tests/CompilerIndices.lean) reject
overlapping mutable slots and missing index operands.

### Comparing types

The [type schema](Blood/Compiler/Schema.lean) includes all 19
[`TyNode` constructors](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/ir/ty.blood#L65-L90).
The execution verifier still rejects types outside its supported fragment.
[`typed_closed`](Blood/Compiler/Types/Closed.lean) proves every type table
accepted by the graph verifier contains no inference variables and every
child refers to a present row. This permits cycles and repeated IDs.

[`Ty.withChildren_iff`](Blood/Compiler/Types/Children.lean) characterizes
child replacement with an explicit arity check. It preserves the entire
head including slot paths, binders and failure forwarding. Rebuilding
with the original children is the identity. Rebuilding with remapped IDs
implements relocation. Signature children are visited in declaration
order with the result last.

[`expand_iff`](Blood/Compiler/Types/Exact.lean) proves one step of the
Lean model of `ty_step` and `ty_kid` succeeds exactly on matching heads
and arities, with no unresolved variable at either head. It produces
precisely the ordered pairs of children that still need comparison.
The caller supplies the two path resolvers. `Distinct` gives the same
obligations as `Exact`, up to renaming that rule on a view child.

The [matrix replay](Tests/Types/Replay.lean) checks the upstream test
matrix against the executable model. Its two arenas include all 19
constructors at different offsets. All 5,934 responses under the three
rules agree, including one absent row and column. The replay also
checks replacement and all three child access patterns, and verifies
503 nodes with 126 child edges from the 129 exported graphs. This
finite comparison uses actual compiler output.

The [checked decoder](Tests/Types/Linked.lean) ties the general result
to the [pinned declarations](Tests/Types/Source.lean). The typed
interpreter runs `ty_step`, `ty_kid`, the absent-ID helper, the leaf
predicate and the binder loop. `decoder_exact` proves agreement for
arbitrary pairs of tables, indices and view rules, including mismatched
or absent rows. [Ordered pattern guards](Blood/Compiler/Types/Program/Arms.lean)
check both leading views before considering either unilateral collapse.
The parsed binder convention and both `Rel` helpers also agree with the
read and write policies.

[`source_decision`](Tests/Types/Linked.lean) runs these declarations in
the [work list](Blood/Compiler/Types/Program/Decoder.lean) below. It
distinguishes interpreter failure, exhausted budget and type disagreement,
and excludes the first two for closed tables and valid roots. The outer
walks and name resolvers are Lean models. The interpreter uses
mathematical indices and assumes representable vector lengths.

The [child traversal proofs](Tests/Types/Children.lean) check the
declarations of `ty_child_at`, `ty_children`, `ty_with_children` and
`ty_stored`. The interpreter either clones a stored vector or grows
one prefix until the next lookup reports absence. The replacement
proof requires the documented child count. The caller supplies it
automatically when mapping over the collected IDs. The [relocation
theorem](Tests/Types/Copy.lean) uses these declarations to append a
graph at fresh offsets and proves comparisons of its roots are unchanged.
[Subgraph copies](Blood/Compiler/Types/Copy.lean) can share or merge
rows as long as all edges and resolved names agree.

[`lossless_iff`](Tests/Types/Casts.lean) proves the parsed cast predicate
accepts two positive-width integers exactly when the destination
represents all source values. Every rejection loses a minimum or maximum.
The same file connects those endpoints to the verifier's word bounds.
This establishes the guard's decision, leaving the runtime semantics of
casts to a separate proof.

#### Equality of cyclic type graphs

[`Arena.Same`](Blood/Compiler/Types/Observe.lean) means every finite path
through the children reveals the same label and arity on both sides.
Two cycles of different lengths can denote the same type. Neither an
unfolding depth cut-off nor identical row numbering is required.

[`physical_exact`](Blood/Compiler/Types/Inline.lean) proves the Lean
models of both exact comparison walks terminate and accept precisely
this relation. Rejection implies a finite distinguishing path. This
requires closed tables with at most 2³² rows and two present roots.
[`checker_emitter`](Blood/Compiler/Types/Inline.lean) proves agreement
when the two walks use a common interpretation of nominal names.

* [Soundness](Blood/Compiler/Types/Sound.lean) proves agreement to every
  depth even when a pair enters the memo before visiting its children.
  [Termination](Blood/Compiler/Types/Termination.lean) bounds work by
  charging each expansion to one free inline step or a fresh key.
* The [vector model](Blood/Compiler/Types/Buffer.lean) removes both stack
  tails together or advances one shared queue cursor. The
  [simulation](Blood/Compiler/Types/Driver.lean) uses the [packed
  u64 key](Blood/Compiler/Types/Physical.lean), skips equal IDs and starts
  memoizing at the seventeenth nontrivial pair. The inline chain stays
  in registers until a wider node or the 16-step cutoff.
* [Tests](Tests/Types/Walk.lean) apply the theorem to every pair of valid
  roots in the 129 graphs. Both models reproduce the compiler suite's
  expected answers on two copies of the 42-row matrix. Additional
  examples include a back edge before a mismatching sibling and a ring
  long enough to leave the inline loop.

The models abstract set allocation, machine-size counters and vector
capacity. The agreement theorem concerns exact comparison in a single
table. The checker can report malformed input outside its hypotheses.

#### Read and write comparison

[`compare_correct`](Blood/Compiler/Types/Checking.lean) covers all three
view policies on the same domain. For reads, either both chains consist
entirely of views, or peeling leading shared views yields two exactly
equal trees. [Read equivalence](Blood/Compiler/Types/Read.lean) is
reflexive, symmetric and transitive there. The write policy used by
`mut` and `move` preserves the outer view.

The [two-cursor proof](Blood/Compiler/Types/Floyd.lean) handles any
number of warm-up steps. A finite orbit has a first terminal row or
contains a repeat. In the latter case a positive multiple of the period
gives a meeting time. [Peeling](Blood/Compiler/Types/Views.lean)
distinguishes a cycle, a concrete head and the first missing row, even
on malformed chains.

[`invariant_child` and `reject_nested`](Blood/Compiler/Types/Nested.lean)
show why reading a `view str` as `str` does not allow reading a
`Vec<view str>` as `Vec<str>`. The same invariant applies to a function's
parameters and result. [Tests](Tests/Types/Views.lean) cover the three
rules, long chains, missing rows and a cycle reached after a long tail.
These are equality tests on existing types. The checker separately
infers new types and inserts coercions.

### Transactional inference

[The source checks](Tests/Infer/TrailSource.lean) cover the constructor,
mark, slot write, close and rollback routines in `compiler/check/types/infer.blood`.
The interpreter reads the actual slot and rank columns independently.
It represents undo and mark stacks newest first, converting them back
to vector order at the [column boundary](Blood/Compiler/Infer/Trail/Language.lean).

[`transaction`](Tests/Infer/Trail.lean) proves that rolling back a mark
restores the entire initial journal and outer marks. It requires an
initially empty undo buffer when no mark is open and enough room to
append the new mark. Each slot write at a valid index preserves
[`Changes`](Blood/Compiler/Infer/Trail/Changes.lean) when its undo entry
fits. These effects compose, including rank changes and committed inner
transactions. Two marks can have the same offset and still close one at
a time. A [loop proof](Blood/Compiler/Infer/Trail/Execute.lean) gives the
exact number of iterations as the number of saved writes since the mark.
The transaction theorem concerns these mutable columns. It assumes a
well-scoped caller and does not undo the allocation of fresh variables.

[`compression`](Tests/Infer/Find.lean) checks both passes of the parsed
`find` against an arbitrary forest. With no open mark it redirects
exactly the visited links to their representative. With an open mark
it leaves the table untouched. All classes, ranks, marks and saved rows
survive. The implementation correspondence also covers dangling links
and cycles, using the same row-count limit as Blood.

[`canonical`](Tests/Infer/Resolve.lean) links the parsed `resolve` loop
to this lookup. Given a [valid table](Blood/Compiler/Infer/Resolve/Invariant.lean),
an in-range input and a hop limit that fits in `u64`, it returns the
unique concrete head or canonical unbound variable. Resolving that
result again leaves both the ID and the entire post-state unchanged.
Children of a concrete head may still contain unresolved variables.
The separate correspondence theorem `resolve_eq` needs only the size
bound, including for malformed tables.

[`union_correct`](Tests/Infer/Union/Linked.lean) runs the parsed
`union_vars` with its three parsed imports. Given two unsolved variables,
a valid ranked table and space to log two writes, success identifies
[exactly the two input classes](Blood/Compiler/Infer/Union/Spec.lean).
Concrete bindings and the winning origin survive. Candidate literal
families are the intersection of the two original restrictions. Fitting
each literal to its numeric width is a separate operation. Incompatible
families report the original left and right root IDs. An open checkpoint
prevents even compression writes on that failure.

The [rank invariant](Blood/Compiler/Infer/Union/Rank.lean) requires a
class of rank `r` to have at least `2^r` members. Merging equal ranks
adds their populations, so this invariant survives. It puts every rank
below 64 when the number of variables fits in a `u64`, justifying the
byte increment. The proof also covers the shared undo entry when both
the rank and the constraint change. [Twelve native calls](Tests/Infer/Union/Cross.lean)
check the resulting columns, three mismatches and two nested rollbacks.

[`occurs_correct`](Tests/Infer/Occurs/Linked.lean) interprets the complete
`InferTable.occurs` declaration with the parsed `find`, `resolve` and
`ty_child_at` routines. It returns true exactly when a finite path from
the starting type, through resolved heads and their children, reaches
an unbound variable in the queried class. The proof requires a valid
variable table, an in-range variable, representable loop bounds and
[valid generation stamps](Blood/Compiler/Infer/Occurs/Scratch.lean).
The type graph can contain cycles, shared children and missing IDs.

Every resolved row contributes its outgoing edges at most once. This
gives a [queue bound](Blood/Compiler/Infer/Occurs/Queue.lean) of one
seed plus the total number of child entries, including repetitions.
The proof covers early returns, stamp rollover, reuse of old storage
and path compression. With a mark open only scratch can change.
The interpreter models vector resizing, the uniform stamp clear and
primitive arithmetic directly. [Fourteen native calls](Tests/Infer/Occurs/Cross.lean)
check both the answer and the resulting arena, stamps and queue.

[`bind_correct`](Tests/Infer/Bind/Linked.lean) executes the parsed
`bind_var` with all five parsed callees. On a valid ranked table with
an unsolved left variable and the space required by union and search,
a successful call gives every alias in that class and the input type
the same resolved head. A failure can compress paths and change scratch,
but leaves the classes and their labels unchanged. The parsed rollback
and commit laws cover both outcomes.

The [type dependency graph](Blood/Compiler/Infer/Bind/Dependency.lean)
has an edge for each child and an edge from each reference to a bound
class to its assigned type. This is separate from the parent forest.
Starting with a well-founded graph, binding preserves well-foundedness.
For a concrete target, [`bind_cycle_iff`](Tests/Infer/Bind/Linked.lean)
proves a cycle error occurs exactly when the proposed assignment would
break that property. The proof includes indirect occurrences through
earlier bindings. [Thirteen native calls](Tests/Infer/Bind/Cross.lean)
exercise both forms of success, both kinds of failure and two rollbacks.

#### Transactional unification

The combined [`Checked.with_signatures`](Tests/Infer/Unify/Transaction.lean)
theorem runs the parsed wrapper, both recursive comparisons, the
signature and vector helpers and the inference-table operations.
Given a sound acyclic arena, a clean journal and the arithmetic bounds
below, it returns an answer within `2 * nodes.length + 1` unifier
levels. Success establishes the equation in the final state. Failure
restores the arena and leaves the scratch changes visible. Either
outcome preserves prior solutions. `Checked.native` links all 23
captured native answers to this same program.

This is a source-level result for the [pinned revision](bridge/README.md).
It uses the typed interpreter and its representations of tables, vectors,
sets and machine values. It does not verify the native backend or show
that every caller establishes the input conditions.

The [public wrapper](Tests/Infer/Unify/Linked.lean) checks the complete
`InferTable.unify` declaration. The [interpreter](Blood/Prove/Source/Typed/Control/Fallible.lean)
executes the registered `errdefer` rollback on a typed failure and
propagates the diagnostic. Success closes the mark. An unsupported
execution provides no result. Identical input IDs return without calling
the solver.

[`unify_run`](Tests/Infer/Unify/Linked.lean) gives the exact call order
for any recursive solver. Given a clean initial journal, space for one
mark and a recursive call that journals its writes, all three errors
restore the original arena and preserve the exact diagnostic and final
scratch storage. Success commits once. An enclosing rollback can still
undo the result even when both marks have the same undo offset.
[Controls](Tests/Infer/Unify/Controls.lean) exercise a rank and link
change under nested marks and reject a missing rollback in the source.

The [recursive model](Blood/Compiler/Infer/Unify/Solve.lean) compares
resolved heads, checks nominal identity and parameter conventions,
and passes one cache and one inference state through each ordered list
of children. In a read comparison, two views expose their elements under
the same policy. Borrowing an unwrapped actual switches to exact matching
against the expected element. This [preserves inner views](Tests/Infer/Unify/Cross.lean)
when the actual is an inference variable. The cache skips
the first 16 eligible pairs. Insertion waits for the last child to
succeed. A separate [read probe](Blood/Compiler/Infer/Unify/Diagnostic.lean)
selects between the two mismatch diagnostics.

[`Read.same_eq`](Tests/Infer/Unify/Probe.lean) checks the three
[diagnostic declarations](Tests/Infer/Unify/ProbeSource.lean).
The probe starts with a private cache. A successful child passes
the precise new cache to its sibling. A failed child stops the
walk, so [the model](Blood/Compiler/Infer/Unify/Probe/Correspondence.lean)
may discard its cache. Neither outcome changes the marked receiver.
A separate depth argument bounds the probe even on cyclic tables.
[Controls](Tests/Infer/Unify/ProbeControls.lean) distinguish an empty
body, missing IDs, a recursive cycle, a nested read view and the raw
function-signature comparison used by this revision.

[`reversible`](Blood/Compiler/Infer/Unify/Journal.lean) discharges the
journaling premise for every completed execution of the model at any
depth bound, even on malformed inputs. This uses the
[two-entry bound](Blood/Compiler/Infer/Bind/Effects.lean) for binding
without assuming a valid forest. A depth limit reached during execution
produces no certificate. [The 23 native calls](Tests/Infer/Unify/Cross.lean)
agree with the parsed wrapper and modeled recursive body on every
projected column, including the 11 failures.

The [private recursion step](Tests/Infer/Unify/Step.lean) checks the
entire `infer_unify_go` declaration. [Its interpreter](Blood/Compiler/Infer/Unify/Step/Execute.lean)
preserves the sequence of calls for arbitrary imports, including an
unsupported call, a typed failure after partial writes, or an early
return from a cache hit. [`recurse_eq`](Tests/Infer/Unify/Recurse.lean)
uses this checked body at **every depth** and proves equality with the
model. Its [imports](Blood/Compiler/Infer/Unify/Step/Model.lean) supply
the resolver, union and binding operations, view diagnostic, cache
allowance and concrete decomposition. The set is represented by
membership, and nonempty signature lookup is a parameter.

[Four checked declarations](Tests/Infer/Unify/Signatures.lean) implement
that parameter from the observed fields of a Blood signature table.
For each nonempty direct path, `row_iff` characterizes a successful
`row_at` by its root slot and a [route](Blood/Compiler/Infer/Unify/Nominal/Model.lean)
of visible dependencies. Every intermediate row and the final target
must lie below `sig_count`. Padding is hidden only when the vector of
logical lengths aligns with the physical rows. The proof covers empty
and forwarded paths, absent entries and arbitrary skip counts.

[`same_iff`](Tests/Infer/Unify/Nominal.lean) links `infer_same_nominal`
to that checked lookup. Distinct spellings can agree through a common
signature, while two unresolved names agree only if both their slots
and forwarding flags agree. This models the table supplied to the
checker. Construction of the table from modules is a separate question.

[Two parsed helpers](Tests/Infer/Unify/Helpers.lean) justify the
allowance and the view-stripping call when binding a left variable.
`infer_strip_view` takes at most one hop per body row and one last
guard visit. The proof includes cyclic chains and missing elements.
`infer_memoize_pair` stops decrementing at zero and leaves all solved
pairs untouched.

[Three vector routines](Tests/Infer/Unify/Vectors.lean) check the
parameter conventions and compare ordered type and parameter
vectors. The binder check establishes the length premise needed
by the parameter loop. [`signature_order`](Tests/Infer/Unify/Vectors.lean)
proves that appending the return type to the parameter pairs gives
exactly the same effects and result as the source's two calls, even
when a parameter fails before the return type is reached.

The [concrete comparison](Tests/Infer/Unify/Concrete.lean) checks
the entire `infer_unify_concrete` declaration, including the final
wildcard. [Dispatch](Blood/Compiler/Infer/Unify/Concrete/Dispatch.lean)
covers all pairs of the 19 node constructors. The
[ordered equations](Blood/Compiler/Infer/Unify/Concrete/Equations.lean)
agree with the model for arbitrary payloads. A mismatch in the head
prevents all child calls. A failing child returns its own diagnostic,
cache and inference state. Only views pass the caller's relation on
to a child.

[`structural_total`](Tests/Infer/Unify/Concrete.lean) uses that parsed
comparison, the parsed vector routines and the cache allowance at every
depth. `with_signatures` also supplies the checked signature walk.
These statements use model imports for resolution, union, binding
and the read probe that chooses a view diagnostic.

[`Primitives.total`](Tests/Infer/Unify/Primitives.lean) links the
parsed resolver, union and binding programs at every recursive call.
It only requires the diagnostic probe's answer and preservation of
the active table. [The link proof](Blood/Compiler/Infer/Unify/Step/Link.lean)
also handles an exhausted child. A completed sibling provides the
next sibling's preconditions, including after a merge or assignment.
The 23 native transactions meet these preconditions.

[The journal bound](Blood/Compiler/Infer/Unify/Capacity.lean) reserves
two undo entries per free root at entry. A union saves at most two
rows and consumes one free root. A binding consumes a root and saves
one row. Resolution and the occurs check leave a marked arena intact.
Consequently, the current undo length plus twice the remaining free
root count never increases across a completed call, even a failed
one. [`Limits`](Blood/Compiler/Infer/Unify/Limits.lean) combines that
bound with the resolver hop and occurs queue bounds. Each must fit
in a 64-bit word. The conditions also hold for the next transaction
on the same body.

[`unify_total`](Tests/Infer/Unify/Correct.lean) proves that the parsed
wrapper with this recursive model returns an answer at depth
`2 * nodes.length + 1`. It requires a valid acyclic inference state, a
clean journal and space for one mark. [Each descent](Blood/Compiler/Infer/Unify/Depth.lean)
consumes a previously unvisited row on at least one side. Earlier
assignments can make a later subtree deeper, so the argument tracks
ancestors through changes to the forest. The bound limits stack depth.
It places no limit on sibling count. [Extra depth](Blood/Compiler/Infer/Unify/Stable.lean)
cannot change a completed result.

[`unify_correct`](Tests/Infer/Unify/Correct.lean) proves that every
successful result satisfies the [requested equation](Blood/Compiler/Infer/Unify/Agreement.lean)
in the final arena, including the directional rules for Never and
read views. The [contract](Blood/Compiler/Infer/Unify/Correct.lean)
preserves earlier solutions across both success and failure. The
cache proof requires exact agreement in the current arena for every
recorded pair. The native samples supply all hypotheses, including a
[checked topological order](Blood/Compiler/Infer/Unify/Order.lean) for
the children and substitutions. The proof makes no claim that every
rejection rules out every possible substitution.

#### Repeated calls and initialization

[`Checked.many`](Tests/Infer/Unify/Sequence.lean) runs an arbitrary
list of equations on a single body, allowing further calls after a
rejection. It preserves request order and proves every successful
equation in the same final arena. The [budget](Blood/Compiler/Infer/Unify/Sequence.lean)
for the entire sequence is still two journal entries per initially
free root. `speculate_total` opens an extra mark and rolls back the
whole sequence using that budget. The resulting arena is exactly the
caller's, and its new scratch is safe for the next search.

The [native replay](Tests/Infer/Unify/Replay.lean) joins seven successive
calls in the [Blood harness](bridge/inference_tests.blood), including
a merge, a failed occurs check and a binding. It checks the outer
rollback against the next captured input and executes the eighth
call from the restored state.

The [constructor](Tests/Infer/Fresh/Initial.lean) supplies all the
preconditions for an initially empty body. An existing type table
can also start with this empty inference table given a checked
acyclic order, no inference references and the arithmetic bounds.
Both immutable columns stay aligned across calls.

#### Adding variables and structural types

The [allocation proof](Blood/Compiler/Infer/Fresh/Correct.lean) starts
at the point where the interner appends the requested inference row.
No earlier row can name the new variable. The number of variables is
bounded by the number of type rows, so room for a new type ID also
provides room for its variable ID. A fresh root adds two potential
undo entries. With no open caller mark the row limit already implies
the required journal space.

Adding this row preserves all old paths, class populations, dependency
edges and normalized heads. The [composition theorem](Tests/Infer/Fresh/Growth.lean)
runs the checked comparisons after allocation and keeps all earlier
solutions, the new name and the diagnostic origin. Two native inputs
are reconstructed from the empty table and the initial unit type.
[Structural rows](Blood/Compiler/Infer/Fresh/Concrete.lean) may use
variables as children. Their acyclicity proof requires old child IDs
to be in bounds and the new children to point into the existing body.
The tests exhibit a two-row cycle when the first requirement is dropped.

The [typed allocator](Blood/Compiler/Infer/Fresh/Source/Execute.lean)
executes the parsed `InferTable.fresh` with all three mutable parameters.
Its [source contract](Tests/Infer/Fresh/Execute.lean) separates the
effect of `sig_type_intern_with` from publishing the variable. On error
it returns the import's updated types and index and leaves the entire
inference table unchanged. On an append it proves the allocation result
above. The [site projection](Blood/Compiler/Infer/Fresh/Source/Site.lean)
checks every expectation variant. The [parsed lookups](Tests/Infer/Fresh/Lookup.lean)
retain the original name and provenance across solver edits.

#### Interning and first-use numbering

[`Intern.borrow_correct`](Blood/Compiler/Infer/Intern/Correct.lean)
proves that the interning model returns the first equal row or
appends once at the old length. This holds for every stable node hash,
including arbitrary collisions. [Linear probing](Blood/Compiler/Infer/Intern/Total.lean)
visits at most one full revolution. [Placement](Blood/Compiler/Infer/Intern/Insert.lean)
preserves earlier searches and indexes duplicates under their first ID.
The same proof handles [rehashing and backfilling](Blood/Compiler/Infer/Intern/Fill.lean).
The capacity proof includes the growth triggered by the final legal
32-bit ordinal.

The [caller invariant](Blood/Compiler/Infer/Intern/Sync.lean) admits
an empty index, external appends to a matching prefix, and a shrink
below the indexed count. A caller replacing rows at the same length
must invalidate the index first. The [tests](Tests/Infer/Intern/Collision.lean)
give a counterexample for that precondition and check wraparound,
missing columns and load thresholds. The [allocator theorem](Tests/Infer/Intern/Allocate.lean)
combines this model with the parsed allocation body. The type-count
error case assumes that the variable ordinal made before the call
fits its own 32-bit representation.

The [parsed constructor and linear search](Tests/Infer/Intern/Linear.lean)
and [both parsed bucket loops](Tests/Infer/Intern/Loops.lean) implement
the model on its successful paths. The probe returns the exact terminal
bucket even on a miss. Placement checks the narrowing conversion, writes
only on a miss and preserves the original ID on a duplicate. The proofs
account for short-circuiting the row read when hashes differ and for
wrapping the slot after a collision. The interpreter fails on any call
to an unlinked function.

[`Tests.Intern.correct`](Tests/Infer/Intern/Borrow.lean) connects
`TypeInterner.intern_borrowed` to all its parsed interning helpers.
Starting with the caller invariant and space for one more ordinal,
execution returns the first equal ID or appends exactly once. The
updated index is usable on the next call. This includes synchronization
that changes the cache on a hit, growth with up to 29 doublings,
and replaying every cached ordinal when the insertion itself triggers
growth. The [threshold](Tests/Infer/Intern/Sync.lean) is checked
against the pinned constant. The hash remains an arbitrary pure
function of the modeled row. The proof assumes the vector primitives
can allocate the required storage.

[`Tests.Signature.total`](Tests/Infer/Intern/Checked.lean) runs the
parsed fresh allocator with the signature guards and the borrowed
interner linked. In a valid state with no outstanding transaction, a
table containing Unit and at most 2^32 rows either returns a new
singleton and its canonical ID or reports the parsed malformed
diagnostic without changing the three mutable arguments. Unit ensures
the variable ordinal made before the count check is representable even
on the first call with a full type table. With open marks the success
theorem takes the additional journal bound explicitly.

The signature layer preserves all other checker cache fields. Its
[size guard](Tests/Infer/Intern/Wrapper.lean) checks the parsed early
return for every non-aggregate type, including inference variables.
Arrays, tuples and SIMD rows enter a separate layout calculation.
The current interpreter stops there.

The [native replay](Tests/Infer/Intern/Replay.lean) compares eight
consecutive borrowed calls against the parsed source. Each step uses
the previous cache, checks the external edit, and compares the returned
ID, node vector, cached hashes, buckets and indexed count. A separate
vector compares the [word hash](Blood/Compiler/Infer/Intern/Structural.lean)
with one native example of each of the nineteen type constructors.

#### Finalizing inferred types

[Zonking](Blood/Compiler/Infer/Zonk/Model.lean) replaces inference
variables by their solutions. Its [specification](Blood/Compiler/Infer/Zonk/Specification.lean)
reads the original substitutions throughout a call. A closed result
has no inference variables anywhere below it. It retains the constructor,
dimensions, raw nominal paths, binder order and every child position.
A blocked result identifies the first unbound representative in child
order, including evidence that all earlier siblings were solvable.

The [walk proof](Blood/Compiler/Infer/Zonk/Walk.lean) assumes an acyclic
substitution graph, scoped child IDs, valid variable columns and a
reusable memo and interner. A depth of one more than the original
row count suffices. A generation can wrap, and stale entries can hold
arbitrary values. Each active parent reserves one possible append.
The [allocation bound](Blood/Compiler/Infer/Zonk/Budget.lean) limits
the final table to twice its initial length even for an entire batch.

[Single](Blood/Compiler/Infer/Zonk/Single.lean) covers the leaf fast
path, exact origin lookup and out-of-range rejection.
[Repeating a successful call](Blood/Compiler/Infer/Zonk/Repeat.lean)
on its output returns the same ID and changes at most the memo, even
with no space left. [Batch](Blood/Compiler/Infer/Zonk/Batch.lean)
distinguishes skipped roots from blocked ones and forwards signature
errors. For each requested position in a completed batch, an answer
exists exactly when that root was solvable.

[The composition theorem](Tests/Infer/Zonk/Pipeline.lean) feeds
arbitrary sequences of parsed unification calls into this model.
All successful equations still hold afterward. Resuming the solver
also requires the new edge count to fit its queue bound.
[The signature model](Blood/Compiler/Infer/Zonk/Signature.lean)
uses the borrowed interner and type-count guard. With room for one
append per original row, any rejection must come from an aggregate
layout check. The aggregate calculation is a parameter. These
finalization theorems concern the model. Connecting the public
entry points and the memo loop to their parsed Blood bodies remains
open. [Reduction tests](Tests/Infer/Zonk/Cases.lean) reuse the native
binding fixture before and after solving its last free variable.

### Place overlap and hole identity

The [shared rule](Blood/Compiler/Overlap/Specification.lean) distinguishes
equality, strict prefixes, distinct structural fields and an unknown
overlap. Only the first difference can prove separation. For example,
different union members cannot be separated by looking at later fields.
[`cfgAlias_iff`](Blood/Compiler/Overlap/Typed.lean) proves that for two
places with a common checked type table, the rule exactly recovers
the slot verifier's `Separate` criterion. Without the typing premise,
different projection kinds can give [a counterexample](Tests/Overlap.lean).
`alias_read_only` proves that a possible overlap between two distinct
slots of a verified graph makes every access to the parameter a read.

[`chain_alias`](Blood/Compiler/Overlap/Projection.lean) allows arbitrary
renaming of CFG index registers into BIR registers. A hole retains
the register. [`chain_holes`](Blood/Compiler/Overlap/Projection.lean)
proves equality of hole lists is equivalent to equality of CFG paths
under an injective renaming. Both results assume corresponding
projections, including representable field numbers. They concern
logical places, without assuming arbitrary dereferences are disjoint.
[`PlaceSource`](Tests/PlaceSource.lean) locates and parses the 12 helpers in
the complete [compiler module](bridge/upstream/place_overlap.blood)
and reads the [custom equality method](bridge/upstream/path_step.blood).

[`complete`](Tests/Overlap/Bridge.lean) checks every parsed helper against a
[typed program](Blood/Compiler/Overlap/Source/Scan.lean). The
[interpreter](Blood/Prove/Source/Typed/Block.lean) has explicit lexical
bindings, pattern matching, short-circuiting, checked indexing, range
iteration and returns. Its imports start empty. The [first layer](Tests/Overlap/Project.lean)
links the checked equality, projection and structural tests. It proves
hole equality is preserved across lowering with an injective index map.
[`three_agree`](Tests/Overlap/Scans.lean) proves the reference, CFG and BIR
scans agree for arbitrary corresponding chains, including unrelated
register numbers. [`changes_disjoint`](Tests/Overlap/Bridge.lean) proves
both root-aware routines return false for distinct checked slots when
one containing parameter is changed. This assumes the root comparison
and projections are preserved by lowering. It does not verify the pass
that chooses BIR registers or the machine layout of arbitrary objects.

[The indexed ownership proof](Tests/Vacancies/Linked.lean) links the
source of `flow_join_vacancies` and `flow_refill` to their four checked
helpers. The results include the mutated vectors, witness order and change
flags. A join retains each distinct take. A slot stays definitely empty
exactly when both predecessors agree that it is empty, even if different
takes made the holes. A store clears all matching witnesses, including
uncertain ones. [The progress bound](Blood/Compiler/Own/Vacancies/Progress.lean)
limits the number of changes to twice the number of possible take keys
at a block over any sequence of incoming rows.

[`analyze_iff`](Tests/Vacancies/Linked.lean) joins any nonempty finite
family of event paths within the vector bounds. The store reports a
refill exactly for an indexed slot left empty on every path.
[`after_take`](Tests/Vacancies/Identity.lean) connects a single take and
the checked refill to the original places in a validated ownership table.
The root and all projections must agree after substituting value names
for index registers. This implies the same concrete path when the two
valuations agree on shared names. The
[graph checker](Blood/Compiler/Own/Vacancies/Sound.lean) validates each
incoming edge, including the external entry, against a proposed set of
block rows. Its [forward analysis](Blood/Compiler/Dataflow/Certificate.lean)
lifts local checks to arbitrary finite paths through loops.

[The stronger check](Blood/Compiler/Own/Vacancies/Witness.lean) also
requires an execution exhibiting each reported answer. It explores
two states per label for the chosen slot and [proves the bound](Blood/Compiler/Dataflow/Reachability.lean).
[`compiler_store`](Tests/Vacancies/Cross.lean) applies both directions to
13 compiler graphs, with 59 blocks, 16 takes and 15 indexed linear stores.
Each `IntoEmpty` has a matching vacancy on every path. Each `ReplaceOld`
has a path without a matching vacancy. This is over the exported control
graph and its value names, without branch feasibility constraints.

[The identity replay](Tests/Numbers/Replay.lean) reconstructs all 83 local
entries and 215 temporary names from 311 projected operations. It checks
that an extra sweep leaves both tables unchanged. One graph needs two
sweeps. The rest settle in one. [The parsed cast predicate](Tests/Numbers/Casts.lean)
agrees with the mode model on the integer projection of any type table.
[Integer conversion](Blood/Compiler/Types/Integer.lean) preserves all the
source values exactly when that predicate accepts on positive widths.
Changing signedness twice at fixed width can restore an index even when
both casts individually fail the predicate. Different names alone cannot
prove different runtime elements.

[The origin check](Blood/Compiler/Own/Numbers/Consistent.lean) derives the
meaning of each index independently of how its name was assigned. Symbols
are checked against every possible writer, including mutable uses and
unknown producers. [`matching_take`](Tests/Numbers/Proof.lean) proves that
on every path to an accepted indexed store in these graphs, a take reached
the same logical location with no intervening indexed store. The two
accesses may read different registers in different states. Both must
have defined index reads under the same input parameters and the projected
integer operations. This proof does not cover mutations outside the
projection, pointer identity, the complete mode and flow algorithms or
extraction.

#### Indexed stores in the BIR ownership verifier

[Blood #2255](https://github.com/anomalyco/blood/issues/2255) tracks a
same-index refill that flow accepts and BIR rejects. The [typed
interpreter](Blood/Prove/Source/Typed/Check.lean) distinguishes a Blood
diagnostic from an undefined table access. The [source link](Tests/BIR/Stores/Source.lean)
covers the indexed-store guard, its bound and linearity checks, the
diagnostic constructor and both BIR type helpers. The error projection
assumes a total origin lookup and keeps the block, instruction and rule.

[`fillOccupied_iff`](Tests/BIR/Stores/Linked.lean) characterizes the
parsed guard for any StorePlace with its expected operation tag. It
rejects an in-range root with `FillOccupied` exactly when the path
contains an index and the final projection's type has linearity byte 1.
Byte 2 or an invalid root on an indexed path produces `Dimensions`. A
missing linearity entry yields zero. Changing the ownership note alone
leaves the result unchanged.

[`disagreement`](Tests/BIR/Stores/Cross.lean) checks six emitted stores
against their CFG operations, local roots, projection paths, index
registers and source registers. On every path to each of these stores,
the parsed flow refill succeeds. The writer emits a plain store and the
guard reproduces the full verifier's error at that instruction. A direct
field and a non-linear element pass both checks. [The address theorem](Tests/BIR/Stores/Controls.lean)
connects each emitted destination to its earlier take under the index
read assumptions above. These observations use the compiler's test gate.
The complete writer, operation-tag builder, linearity inference and all
other BIR obligations are outside the guard theorem.

[Ownership path numbering](Blood/Compiler/Own/Machine.lean) models
`own_path_finish_euler` with a top-root iterator, a stack of paired
id/index cursors and two mutable time columns. For a [validated
table](Blood/Compiler/Own/Table.lean), the pass completes in exactly
two writes per path. It never reads outside the table or overflows
the 32-bit clock. [The output](Blood/Compiler/Own/Intervals.lean)
satisfies interval containment exactly when the stored roots agree and
one projection chain is a prefix of the other. Stale time values do
not affect the result. Separate branches can still alias through a
union field or an opaque projection.

[Two parsed Blood queries](Tests/Own/Queries.lean) use those times and
the checked `steps_alias` routine. [The bridge](Blood/Compiler/Own/Export.lean)
checks the child lists, root order, dense coverage, recorded times,
CFG path translation and erasure of index registers for each place.
[The certificate](Tests/Own/Checked.lean) covers 129 compiler tables,
706 ownership paths, 358 CFG paths and 359 places. The query theorem
applies to all 5,728 ordered pairs within these tables. The graph
theorem assumes the stored address corresponds to the place. The
certificate discharges that premise for each exported binding.
The [typed mutable procedure](Blood/Compiler/Own/Euler/Code.lean)
matches all of `own_path_finish_euler`. [Its semantics](Blood/Prove/Source/Typed/Command.lean)
uses separate vectors for ids and cursors. Each subscript, assignment,
clock increment, push and conditional pop is interpreted. The [refinement
proof](Blood/Compiler/Own/Euler/Checked.lean) shows agreement with the
paired cursor machine. [`all_tables`](Tests/Own/Traversal.lean) ties the
parsed procedure to every recorded timestamp, starting from arbitrary
marks. Vector operations here assume ordinary list semantics and
sufficient allocation. The theorem is about this typed interpretation
of the declaration, before lowering by Blood.

[Path interning](Blood/Compiler/Own/Intern/Pool.lean) constructs the
forest required by this proof. [Inserting a child](Blood/Compiler/Own/Intern/Graft.lean)
preserves the parent links and the order of its siblings. [Cache
consistency](Blood/Compiler/Own/Intern/Growth.lean) keeps old ids valid
and makes repeat lookups no-ops. Two requests return the same id
exactly when their entire keys agree. The source has one arena root
slot shared across blocks. [The key model](Blood/Compiler/Own/Intern/Root.lean)
retains that behavior and the block recorded on the first insertion.
It proves all positive alias decisions survive. Full equality with
the CFG comparison holds when the two roots are not conflated.

[`intern_queries`](Tests/Own/Intern.lean) composes arbitrary batches,
the parsed traversal and both parsed queries. A sufficient capacity
bound counts one root plus one path per projection for each input
before deduplication. [Replaying the compiler tables](Blood/Compiler/Own/Intern/Export.lean)
starts from the 347 input CFG paths, then requests the exported keys
in allocation order. Eight graphs gain 11 additional CFG paths after
the initial inputs. Repeating all final requests must leave the
table unchanged and produce exactly the exported mapping. This checks
the result for the supplied keys.

The [representation proof](Blood/Compiler/Own/Raw/Child.lean)
separates the physical path and child-list vectors. It checks sparse
root slots and the reserved 32-bit marker, including gaps created
by growing either vector. [Every parent](Blood/Compiler/Own/Raw/Links.lean)
is an earlier row with exactly one fewer projection. Construction keeps
the element and dereference flags exact. [`physical`](Tests/Own/Raw.lean)
connects this representation to the checked traversal and queries
for every exported table.

[Nine declarations](Tests/Own/Source.lean) account for every function
in the first 118 lines of `compiler/own/types/paths.blood`. The
[insertion proof](Blood/Compiler/Own/Raw/Source/RunChild.lean) checks
the parent reads, vector copy, inherited flags, four writes and
returned id. The [two loops](Blood/Compiler/Own/Raw/Source/Loop.lean)
pass the updated tree and cursor to each subsequent call.
[`decisions`](Tests/Own/Decisions.lean) starts with just a list of
requests, executes the checked initializer and interning calls, then
numbers and queries the result. It requires the sparse indices plus
one to fit in 64 bits and the conservative Euler clock to fit in 32.
`all_exports` repeats the two-phase replay through these same calls.
The driver supplies the requests and records each returned id.
The compiler's demand policy and the internal vector and hash map
implementations remain outside this result.

[Signature paths](Blood/Compiler/Signature/Order.lean) sort by argument
and then by the constructor and payload order of `blood.PathStep`.
For reads, an enclosing path subsumes every extension. For changes
and forwarded loans, [a handle crossing](Blood/Compiler/Signature/Subsumes.lean)
starts another group. Assigning a reference and writing through it
therefore remain distinct. The [stack pass](Blood/Compiler/Signature/Compact/Scan.lean)
retains exactly the minimal paths in sorted order. It proves that
testing the top surviving ancestor is sufficient. The result is unique
for any sorted permutation of the input.

[Argument origins](Blood/Compiler/Signature/Origins.lean) move every
discarded strict storage extension into the held partition before
reducing it. [Incremental merging](Blood/Compiler/Signature/Merge.lean)
agrees with reducing all inputs together. The [caller theorem](Blood/Compiler/Signature/Effects.lean)
proves identical view decisions before and after compaction, plus
preservation across every covered sequence of direct writes.
[All 129 exported graphs](Tests/Signature.lean) already have the
predicted normal forms for 193 reads, 16 changes and 72 origin
sources across 50 output rows. Those graphs export the two
argument-relative origin classes, storage and held.

[Binary search](Blood/Compiler/Signature/Search/Binary.lean) finds
the exact insertion point in at most 64 comparisons when the vector
length fits in a `u64`. For changes, a handle-crossing predecessor
can hide a shorter prefix that still subsumes a query. [The proof
of the retry rule](Blood/Compiler/Signature/Search/Prior.lean) shows
why the common prefix is sufficient and why the search can stop at
the last handle. [Membership](Blood/Compiler/Signature/Search/Lookup.lean)
agrees with existential search. [Incremental updates](Blood/Compiler/Signature/Search/Accumulate.lean)
and batch reduction produce identical ordered rows for inputs with
the same members, even with different duplicates. [The graph tests](Tests/Signature/Lookup.lean)
rebuild rows in reverse order and specialize the proofs to every new
query path on each exported row.

[The source inventory](Tests/Signature/Source.lean) includes 27 routines
in the first 322 lines of `compiler/own/sig/paths.blood` and two
helpers in `compiler/own/sig/ceiling.blood`. The kernel checks the
[parsed declarations](Tests/Signature/Trees.lean) against the pinned
text. [The comparison library](Tests/Signature/Library.lean) executes
eleven of these bodies with typed, ordered call arguments and the
checked `PathStep.eq` method. It proves the same order for the sort
and both full-key comparisons, exact semantics for virtual prefix
keys, and the handle-sensitive subsumption rule. The interpretation
uses constructor and payload order for derived `PathStep.cmp`.

[Both binary searches](Tests/Signature/Bounds.lean) execute the
checked source with mutable locals and the verified comparisons.
The [loop proof](Blood/Compiler/Signature/Code/Seek.lean) tracks
both bounds after each assignment. Both searches finish within
64 iterations for every table with fewer than 2⁶⁴ entries,
including unsorted input. For sorted input, the first insertion position is
exact and the third checked routine, `sg_path_contains`, decides
membership even with duplicate keys or an empty table.

[The two subsumption queries](Tests/Signature/Queries.lean) are
also checked from source. The [backward scan](Blood/Compiler/Signature/Code/Floor.lean)
stops just past the last handle. Each [round](Blood/Compiler/Signature/Code/Round.lean)
computes the exact common prefix, checks the remaining handle
crossings and compares the new candidate before deciding to retry.
Both the prefix length and upper index [strictly decrease](Blood/Compiler/Signature/Search/Termination.lean)
on a retry. The source returns on arbitrary tables with representable
lengths. On canonical tables it decides whether any entry subsumes
the query. `graph_lookup` applies this to every read and change
row in all 129 graphs, for arbitrary u64-sized queries.

[Both in-place passes](Tests/Signature/Compaction.lean) now run
as typed interpretations of the parsed source. The [physical layout
invariant](Blood/Compiler/Signature/Vector/Layout.lean) splits the
vector into a kept prefix, an arbitrary gap and an unread suffix.
It tracks stack indices and both write destinations, including each
replacement through a [consumed temporary](Blood/Compiler/Signature/Vector/Slot.lean).
The vacant value can occur as real input. The storage pass appends
exactly the discarded strict descendants to the existing held vector
before the through-mode pass. The length proofs require room for
the combined inputs in a u64 vector.

The [sort interface](Blood/Compiler/Signature/Vector/Sort.lean)
accepts any algorithm returning a sorted permutation. The replay
uses the checked comparator with a verified insertion sort. The
[insertion wrapper](Tests/Signature/Insert.lean) checks the declared
precondition and uses a [model of the library's push and adjacent
swaps](Blood/Compiler/Signature/Vector/Insert.lean). The concrete
standard-library sort, buffer representation and allocation remain
outside these source proofs.

[Incremental insertion](Tests/Signature/Incremental.lean) runs the
parsed `sg_note`, `sg_note_change` and `sg_note_in` procedures.
The [decomposition](Blood/Compiler/Signature/Note/Regions.lean)
isolates the maximal contiguous covered block. When a deletion
leaves space, the [shift](Blood/Compiler/Signature/Note/Tail.lean)
moves the tail to lower indices through a nonempty gap. The [restore loop](Blood/Compiler/Signature/Note/Back.lean)
consumes the buffered entries in order. The bound includes room
for the intermediate `n + 1`, even when the result is shorter.
With these size bounds, repeated insertion and batch compaction
give the same vector for any ordering and multiplicity of the same
members. [The caller proof](Tests/Signature/Effects.lean) reconstructs
the exported effect rows, preserves the view decision after argument
substitution and proves unchanged views for direct write traces
covered by the inserted summary.

[Source discovery](Tests/Signature/Discovery.lean) runs the parsed
`sg_sort_source`, `sg_note_sources` and `sg_note_source` routines on
all six origin kinds. It checks both input loops, the promotion and
compaction calls, the capacity sums and all five emission loops.
The `CopiedReadOnly` marker is counted separately and emitted once
when present.
The proof models service sort and deduplication over u16 values and
assumes ordinary value semantics for clone and equality. The combined
input lengths must fit in u64. An empty incoming batch preserves its
input verbatim. From an empty row, incremental and batch discovery
give the same ordered output for any streams with equal membership.
Both reconstruct every exported result row.

The [publication proof](Blood/Compiler/Signature/Sources/Program/Within.lean)
uses the parsed `sg_source_covers` comparison on argument sources.
Normalizing both the inferred and published rows leaves the parameter
escape decision unchanged. A promoted held path is authorized by its
original storage path. This checks the row relation independently of
the compiler's outer recursion and inference algorithm.

[Formal loan classification](Tests/Flow/Constructed.lean) starts
with a list of address requests. The checked construction routines
build the table. The [linked source](Tests/Flow/Linked.lean) looks
up the formal root, follows its edges, climbs the physical parent
links and chooses the argument origin. For any supplied classification
of those addresses, a view forwards a lender precisely when a strict
prefix holds a reference, or when a value borrow reaches a reference
on the path itself. A slot-address borrow excludes that last case.
Views, mutable references and slices count as references. An absent
path or writable loan always gives storage. The proof also checks
that inserting this result preserves the existing origin obligations.
The handle column is an input to this theorem.

The [exact suffix and fallback walks](Tests/Flow/Fallback.lean)
distinguish an absent edge from a failed read. The collapse result distinguishes an
exact path from a stored prefix. The fallback keeps the
first element projection on a path, skips subsequent element
projections and preserves the remaining fields. It returns the
longest stored prefix of that sequence, including the starting path
when no edge can be followed. This uses the proved element flag of
each constructed row. The [15 declaration checks](Tests/Flow/Source.lean)
include the two remaining formal helpers in the first 322 lines of
`sig/paths.blood`. All 29 declarations in the signature inventory
now have typed source interpretations and proofs.

[Control](Blood/Compiler/Control.lean) translates each raw block to an
instruction phase and a transfer phase. `Routed.simulate` replays each
execution of the original block table in that graph. `Routed.progress` and
`Routed.clean` transfer the graph theorems back to the exported ordinals for
an instruction semantics with a proved erasure.

[Typing](Blood/Compiler/Typing.lean) checks operand types against the
exported type table, projection edges and register declarations. In
particular, `typed_return` guarantees that every return names a register
with the function's declared result type. A well-typed register can still
be empty. [These tests](Tests/CompilerTyping.lean) separate the two checks.

[Store](Blood/Compiler/Store.lean) gives individual register operations
an ownership semantics. It tracks empty slots, scalars, resource identities
and the actual lender of each loan. Writes revoke all direct loans of the
target. Forwarding an incoming handle is different from borrowing its slot.
[Erasure](Blood/Compiler/Erasure.lean) proves that forgetting owner identities
preserves both success and stuckness through every instruction.

[Check](Blood/Compiler/Check.lean) combines the type and effect checks with
a certificate for reachable stores. [Safety](Blood/Compiler/Safety.lean)
proves the following for every certified body.

- `Verified.instruction` gives an executable next step anywhere in a
  reachable block, including inside the interval between a move and a fill.
- `Verified.clean` restores every borrowed argument on a normal return.
  `Verified.clean_raise` proves the same for declared failures.
- `Verified.view` gives a surviving lender for a returned view and a matching
  shared root entry in the exported result origins. A storage claim can
  cover a larger record. A forwarded claim must name the exact input handle.
- `Verified.component` covers every field of a returned record of views
  and every element of a returned array of views. Fields use individual
  origin rows. Elements share an index-independent row. `typed_record`
  checks constructor arity and the type at each field ordinal.

[CompilerSafety](Tests/CompilerSafety.lean) produces certificates for all
50 fixtures by kernel reduction. It checks the actual identities after the
linear swap, specializes the theorems to the loop and branch examples, and
rejects mutations that leave registers empty, use a revoked loan or omit a
possible return origin. [Package tests](Tests/CompilerPackages.lean) check
field permutation, shared sources, missing fields and omitted alternatives.

[Resources](Blood/Compiler/Resources.lean) proves conservation of resource
identities through each instruction, block prefix and graph arrival.
`Verified.linear` shows every starting identity is delivered to the caller
in a retained argument or the outgoing register. With input places as
names, `Verified.once_per_place` proves each appears exactly once across
both locations. Disjointness of the checked layout supplies uniqueness.

[Exits](Blood/Compiler/Exits.lean) covers normal and failure exits.
Moving out of an argument passed by value consumes private storage.
The moved argument cannot retain an owner when its frame disappears
or lend its storage to a result. `Verified.failure` also checks that the
error register has the declared nominal type at the one-based row.
[Exit tests](Tests/CompilerExits.lean) include a conditional exchange of
linear tokens and a swap that can fail. Failure payloads here are
transferred owners or empty records. The model does not verify the
declaration's Discard constraint, destruction or allocating fresh owners.

## Reading linked BIR

[`Wire.check`](Blood/Compiler/BIR/Wire/Layout.lean) takes bytes and
an expected entry ABI. The [native harness](bridge/bir_tests.blood)
compiles and links twelve separate libraries. The only data it sends
to Lean are their names and [complete BIR 31 byte strings](Tests/BIR/Wire/Modules.hex).
Lean reads the envelope, type and symbol tables, solved functions,
compressed initialization rows and ownership frames, including the
optional presentation-local ordinal of each slot. The
[version check](Tests/BIR/Wire/Validation.lean) binds the decoder to
the compiler's `WIRE_VERSION`. [`wrong_version`](Blood/Compiler/BIR/Wire/Module.lean)
proves rejection of every other version byte.

There are two checks.

1. [Decoding](Blood/Compiler/BIR/Wire/Module.lean) accounts for every
   byte. For every accepted input, `exact_bytes` proves that encoding the
   returned syntax gives exactly the original input. `no_truncation` and
   `no_extension` exclude every strict prefix and extension of that
   file. Each length-delimited function has its own exact boundary.
2. [Table validation](Blood/Compiler/BIR/Wire/Sound.lean) checks that
   the entry is defined, that successors name real blocks and that
   register, slot and loan references fit their domains. A block has a
   complete initialization row, one counted row per instruction, and
   one set of effects per edge. `Tables.capped` bounds the total dense
   size without materializing the runs. `Checked.instruction_at` proves
   that each attached ownership action describes the executable
   operation, down to its register numbers and physical place.
   [Record checks](Blood/Compiler/BIR/Wire/RecordFacts.lean) give
   each record type a unique declaration with a layout reference,
   a position in the layout order and distinct field names. Each field
   points to an existing child type.

The [positive tests](Tests/BIR/Wire/Validation.lean) check names, target
and layout. [Grammar tests](Tests/BIR/Wire/Controls.lean) include
overlong integers and frame boundaries. [Another 22 edits](Tests/BIR/Wire/Mutations.lean)
still decode but fail table validation. They include a copy of the wrong
parameter, a missing edge, and a run claiming 2^62 slots.

This is a strict subset of [BIR 31](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/bir/bir.blood).
It requires solved frames, empty enum, baked, constant, service and
runtime tables, and the supported [instruction tags](Blood/Compiler/BIR/Wire/Instructions.lean).
[Record layouts](Blood/Compiler/BIR/Wire/Records.lean) use default
representation and alignment, absent range attributes, and no interior
mutability or copy attribute. The reader keeps the linearity bit and
each field's visibility.
It preserves origin numbers as data. It does not resolve them to source
positions. It also preserves the distinction between checked and
proof-specialized operations. Structural validation alone does not
justify a removed check, establish an ownership invariant, or prove
that the Blood writer implements the Lean format for arbitrary programs.

### Ownership from linked BIR

Consider `editAndLend(mut x: str, move y: str)`. The checked graph
contains a store to `x`. The [linked BIR](Tests/BIR/Ownership/Views.hex)
also says what happens to the previous value. [`Linked.replacement`](Blood/Compiler/BIR/Ownership/Replace.lean)
proves that every reachable replacing store consumes the old identity
once, invalidates loans of its storage and installs the distinct owner
from the actual source register. The register is empty afterwards.
A subsequent view of `x` must be justified by a new loan.

The [reader](Blood/Compiler/BIR/Ownership/Check.lean) reconstructs the
signature, register and slot layout, ownership instructions and control
flow. Ordinary registers are disjoint from addressable spill slots and
from both private temporaries used during destruction. The comparison
with the graph accounts for lexical scope markers, implicit drops,
replacement, extra view type numbers and a trailing internal never
type with no physical representation. The machine executes the
destructions even though the graph projection omits them.

* [`Linked.sound`](Blood/Compiler/BIR/Ownership/Safety.lean) applies to
  every finite prefix of the physical instruction stream. It gives
  [the combined ownership invariant](#ownership-at-every-instruction)
  and progress at the original instruction numbers. `Linked.cut` also
  covers every intermediate step of a replacement.
* [Register checks](Blood/Compiler/BIR/Ownership/Representation.lean)
  replay the same flow invariant with a representation check at each
  step. Occupied owned registers contain owners. Usable borrowed
  registers carry a lender that is still live.
* A linear ticket containing only a number has a plain register in
  the reference-counting table. [`Linked.plain_record`](Blood/Compiler/BIR/Ownership/Owners.lean)
  proves that it still has a unique unconsumed owner of the original
  type. [`Linked.field`](Blood/Compiler/BIR/Ownership/Address.lean)
  requires the wire's field ordinal and child type to match the actual
  declaration. This also lets `writePair` destroy the second string
  while a live view of the first crosses that write.
* [`Linked.construction`](Blood/Compiler/BIR/Ownership/Packages.lean)
  checks a record's reference, destination and every constructor argument
  against the field table. In `nestedView` the graph uses type 3, the
  instruction uses type 4 and the declaration uses type 7. The
  [field proof](Blood/Compiler/BIR/Ownership/SharedFields.lean) requires
  all three to be views of exactly the same element type.
  `Linked.bundle` gives a live lender and the matching origin claim
  at every returned field. Two fields may share a lender.
* [`Linked.expired`](Blood/Compiler/BIR/Ownership/Expiration.lean)
  distinguishes a private view drop from destruction of an owner. It
  clears the local handle and preserves copies outside that scope.
* [`Linked.view` and `Linked.covered`](Blood/Compiler/BIR/Ownership/Contract.lean)
  tie every returned handle and every access to the original graph's
  origin and effect claims. [`Bounds.endpoints`](Blood/Compiler/BIR/Ownership/Bounds.lean)
  proves the endpoints of a full-string slice when the four preceding
  operations execute successfully. A subscript still needs a dynamic check.

The [fixtures](Tests/BIR/Ownership/Fixtures.lean) pair 34 graphs
with complete modules from the pinned release. They include both
arms of a conditional move, a view kept across an unrelated write and
two shared handles indexed by potentially equal arguments. [Flow controls](Tests/BIR/Ownership/Controls.lean)
change the graph and bytecode together to exercise stale handles and
second moves. [Further tests](Tests/BIR/Ownership/Mutations.lean) alter
loan IDs, runtime guards, register ownership modes and module names.
The [record controls](Tests/BIR/Ownership/RecordControls.lean) include
a bitwise copy of a linear ticket, destruction of the wrong sibling and
a field-type mismatch between the instruction and the declaration.
The [view controls](Tests/BIR/Ownership/PackageControls.lean) transpose
the same two lenders in both the executable and the checked graph,
leaving the origin claims unchanged. The check rejects the result.

The [path evaluator](Blood/Compiler/BIR/Ownership/Replay.lean) runs
the physical instructions without consulting the invariant. Every
successful replay reaches
the stated store with exactly its recorded actions. Every finite run
has such a replay, including the intermediate instruction positions.
[`finished`](Blood/Compiler/BIR/Ownership/Finish.lean) specializes both
directions to returns. The [batch contract](Tests/BIR/Ownership/Routes.lean)
requires 42 concrete returning paths. Each one
supplies the expected payload, owners of the asserted slots and full
exit obligations. An unreachable return cannot satisfy the contract.

In `scoreWhile` the compiler subtracts one with no overflow test.
[`Linked.arithmetic`](Blood/Compiler/BIR/Ownership/Guards.lean)
checks that all incoming edges are true arms of a positive test and
that the next block reloads the same field and subtracts exactly one.
For every successful execution of those reads and that branch, the
[word semantics](Blood/Compiler/BIR/Ownership/Counter.lean) proves
that the operation is defined and returns the mathematical predecessor.
The ownership proof holds for arbitrary iteration counts. The test
executes both an immediate exit and two passes through the loop.

This is an ownership semantics for successful instruction steps. It
models destruction as transfer to a consumer and follows either side
of a branch. Its record cases cover whole linear transfers, records
of views and independently tracked fields of borrowed records. As in the graph
semantics, a formal with projected uses is represented by its accessed
fields. It does not prove the native string runtime, exact string
results, the source-to-graph translation, or the allocator. It requires
one closed library function, no side-table lifetime transitions, and
the [supported instruction forms](Blood/Compiler/BIR/Ownership/Lift.lean).
The graph provides the claims and the tests supply the expected cleanup
order. Compressed reference-counting and liveness rows are structurally
checked. The execution computes its own store and live loans.

## Concrete scalar execution

[Values](Blood/Compiler/Values.lean) resolves a physical address from the
current index registers. `address_type` proves that equal addresses have
the same type whenever both projections resolve. A successful copy checks
all bounds, preserves collection lengths and transfers exactly the selected
bits. The payload model keeps fixed slice lengths and relies on the
ownership pass to guard reads of empty slots.

[Arithmetic](Blood/Compiler/Arithmetic.lean) models 16 unsigned binary
operations with checked and wrapping arithmetic. A successful result fits
its destination, including the Boolean encoding of comparisons.
[Instructions](Blood/Compiler/Instructions.lean) derives a typed payload
operation from each accepted scalar instruction and proves preservation
for the entire memory.

[`Machine.sound`](Blood/Compiler/Machine.lean) combines these proofs with
the ownership certificate. For every `Verified` body passing `scalarBody`,
every typed starting memory and every finite number of blocks, execution
can continue, return a value of the declared type with restored storage,
or trap. The machine follows the actual branch condition. Traps include
out-of-bounds access, checked overflow, excessive shift counts, division
by zero and explicit trap blocks. Missing operands and invalid Boolean
encodings would get stuck and are ruled out by the theorem.

[Machine tests](Tests/CompilerMachine.lean) run the exported loop, both
arms of a comparison, checked and wrapping arithmetic, and indexed reads
and writes. This concrete layer covers unit, Bool and u64 payloads. The
ownership pass also handles the resource and loan graphs described above.

## Source to graph validation

[`Recover.correct`](Blood/Scalar/Scan.lean) checks any exported graph
accepted by the expression validator. For every input and any contents
outside the accessible slice, the graph must produce exactly the value
or trap of the [source expression](Blood/Scalar/Source.lean). The search
bound limits the depth of control flow accepted by this checker.

- [Source normalization](Blood/Scalar/Trace.lean) records arithmetic and
  subscript evaluation order and keeps the two branches separate.
- [Graph reconstruction](Blood/Scalar/Recover.lean) re-encodes each
  proposed action and compares it with the original. [Simulation](Blood/Scalar/Replay.lean)
  preserves the source interpretation of each computed register or
  propagates the precise fault through every remaining continuation.
- [Operator correspondence](Blood/Scalar/Operators.lean) covers all ten
  word-producing operators in both overflow modes. A wrapping function
  still checks division by zero.

The validator handles [20 translations](Tests/Translation.lean),
including an expression containing a conditional, a guarded division,
and `xs[xs[i]]`. [Negative controls](Tests/GraphResults.lean) check
that computing an extra quotient and discarding it can change the outcome.

## Source through emitted LLVM

[`Translation.correct`](Blood/Scalar/Validate.lean) is a single theorem
for **any** accepted source, checked graph and LLVM function in the
scalar language. The validator runs the ownership checker, compares
recovered graph operations with the source, specializes LLVM and compares
the resulting plan with a verified lowering. A successful check gives
equality on all inputs, including the first trap. The graph and target
block budgets can be increased independently after acceptance.

[`Emit.correct`](Blood/Scalar/Emit/Lower.lean) proves the lowering by
induction on expressions. Each branch receives the facts proved on that
path. [The guard rules](Blood/Scalar/Emit/Guards.lean) use interval bounds
and relationships between symbolic values to justify omitted branches.
The lowering also handles checked and masked shifts, the slice size
assumption, pointer arithmetic and repeated loads.
[`simplify_correct`](Blood/LLVM/Simplify.lean) proves that retesting a
condition on immutable inputs has the same result along the current
path. This lets the two plans differ by redundant checks, even if one
plan gets stuck. Other correct optimizations can still be rejected.

[`Batch.verified`](Blood/Scalar/Batch.lean) lifts validation to every
export of a nonempty [canonical source file](Blood/Scalar/Read.lean).
It checks the full source, generated driver, manifest, individual probes,
graph rows and printed LLVM. A certificate cannot skip a definition or
certify the same name twice. [Tests](Tests/Batch.lean) cover mismatched
names, unsupported expressions, changed inputs and duplicate outputs.

The [validation command](bridge/README.md#validate-a-new-file) generates
a standalone [certificate](Tests/Exports/Proof.lean) from a new source
file. The checked-in [ten additional exports](Tests/Exports/exports.blood)
include a branch-bounded multiplication, repeated division, two reads of
the same slice element and a variable rotate expression. Their proof
replays as part of `lake test` without running the compiler.

[`validated`](Tests/Translation.lean) proves that **every input to each of
20 functions** has the same return value or specific trap in three places.

1. A [typed source expression](Blood/Scalar/Source.lean) with checked or
   wrapping arithmetic.
2. The actual [checked graph](Tests/Fixtures.lean) exported from the
   compiler's closed probe. Every graph also passes the ownership and type
   checkers.
3. The [emitted LLVM definition](Tests/Emitted.lean) under the target
   semantics below.

[Mutation tests](Tests/Validate.lean) check that the validator rejects a
missing guard, the wrong trap handler or result, a different graph and
an unjustified no-wrap flag. The older direct calculations for individual
definitions remain as independent tests.

[`exact_source`](Tests/SourceText.lean) checks all 20 bodies and annotations
against the package source. The surrounding driver is literal text.
The native comparison checks that the compiler probe uses the same
definitions without the public export annotation. The probe and executable
are separate compilations. These proofs validate their selected outputs.
Proving the compiler algorithm correct for arbitrary programs remains open.

[The 20 internal definitions](bridge/ir/functions.ll) come from compiling
[this package](bridge/ir/input/functions.blood) at the pinned Blood revision.
[The text theorem](Tests/LLVMText.lean) checks every byte of these definitions
against the printer for the LLVM terms. [Execution proofs](Tests/LLVMProof.lean)
cover every unsigned input, including overflow, division by zero, out-of-range
shift counts, and all indices into a live aligned slice with byte extent
below 2⁶³. A sufficient block budget continues to give the same result
with any additional fuel.

The [target interpreter](Blood/LLVM/Eval.lean) models the used subset of
the [LLVM language reference](https://llvm.org/docs/LangRef.html).
It rejects undefined division, invalid shifts, failed assumptions and
invalid memory accesses. Only a call to the corresponding runtime handler
can produce a trap. Changing the division guard tests that distinction.
[`Residual.correct`](Blood/LLVM/Correct.lean) proves that specializing the
interpreter to a known function preserves every answer, including failure
to produce a defined value. The resulting program keeps every dynamic
check while removing resolved SSA names, stack slots and labels. In
particular, unsigned no-wrap arithmetic requires an in-range result.
The model conservatively rejects even unused poison. The
[arithmetic proofs](Tests/LLVMArithmetic.lean) justify optimized forms. For
example, Blood emits an unchecked division on the positive branch of
`safeDiv`. In `trapOrder` the final addition has the `nuw` flag. Reaching
it implies `x ≤ y` and `y ≠ 0`, so `x / y + (y - x) ≤ y`. The proof also
checks which earlier operation traps and covers both indices in `xs[xs[i]]`.

These statements assume the specified behavior of the handlers and
the validity of the argument allocations. They cover the internal
definitions before LLVM optimization. They do not cover the C wrappers,
metadata definitions, backend optimization, the runtime or machine code.

The [reproduction steps](bridge/README.md#llvm-definitions) include building
the pinned compiler and comparing the generated terms.

### Checking optimized BIR

[`BIR.certified`](Blood/Scalar/BIR/Validate.lean) links the scalar
batch proof to complete libraries in both formats. For every accepted
row, `Linked.exact` identifies the original bytes, `Linked.sound`
gives [ownership safety](#ownership-at-every-instruction) at every
instruction boundary, and `Linked.correct` shows agreement of the
source, checked graph, optimized BIR and internal LLVM definition on
every input. This includes the precise trap and any backing data
outside the live slice.

The [lifter](Blood/Scalar/BIR/Lift.lean) checks placements of read-only
words, borrowed slices, registers and addressable temporaries. It
recreates the reference graph from the decoded instructions. Register
operands must be disjoint from the reserved storage for temporaries.
The verifier compares the entire graph with the one obtained from the
checked-body probe, including branch destinations, index expressions,
ownership transfers and inferred read effects.

The [BIR machine](Blood/Scalar/BIR/Machine.lean) distinguishes ordinary
runtime checks from preconditions on optimized operations. A failed
precondition leaves execution undefined. The [path checker](Blood/Scalar/BIR/Walk.lean)
proves equality of the two machines' states at every block budget.
Facts refer to immutable arguments and expressions. For example, the
second read in `twiceRead` is safe only after the first one succeeds.
In `distance`, successful checked subtraction leaves room to add the
subtrahend back. A wrapping subtraction would require a different proof.

In [`twiceDiv`](Tests/BIR/Scalar/Exports.lean), the compiler removes the
second zero check in `(x / y) / y` in both BIR and LLVM. A previous
successful division or remainder implies that the same divisor expression
is nonzero on this path. The dividend may differ. The first division
still traps on zero.

The [controls](Tests/BIR/Scalar/Optimizations.lean) invert five branches,
remove the first bounds or divisor check, or suppress a necessary overflow
check. All fail the guard proof, including cases where the reference
graph is unchanged.
[Two additional libraries](Tests/BIR/Scalar/Basic.lean) establish a
constant result and checked addition without an LLVM premise.

This part is limited to closed single-definition x86-64 Linux libraries
with plain register ownership, empty before/after and edge actions,
and the supported word and slice instructions. It recomputes safety
from the instructions. It does not verify the computed liveness hints,
an arbitrary BIR interpreter, the linker, or the production serializer
itself. The graph and BIR machines share scalar actions and memory.

## Linking calls

The bridge also exports 21 declarations from one shared program, including
twelve direct tail calls. [Link](Blood/Compiler/Link.lean) resolves nominal
types through each function's own dependency table. It checks the whole
wrapper against its proposed argument acquisitions, target, conventions,
callee summary and return. A mutable argument must originate in a mutable
formal. Borrowed arguments cannot overlap an exclusive argument.

[Candidates](Blood/Compiler/Candidates.lean) extracts the actual alternatives
admitted by a leaf certificate at its return sites. The proofs cover both
root and component loans. [Link tests](Tests/CompilerLink.lean) distinguish
two local slot numbers for the same record, alter a callee signature and
exercise exclusive access to sibling fields.

[Substitution](Blood/Compiler/Substitution.lean) rebases each actual loan
and the callee's effect paths. [Calls](Blood/Compiler/Calls.lean) checks an
acyclic chain of forwarding calls ending in a verified leaf. The leaf itself
may loop. `Entered.preservation` relates every entered function to the
outermost signature, including reads and changes. `Calls.view_preserved`
protects caller storage against writes from any of those frames.

[Return](Blood/Compiler/Return.lean) proves that every returned view and
every component of a package has the same defined lender at the leaf
and the root. The root's origin table must cover it. [Call tests](Tests/CompilerCalls.lean)
check all 21 functions, including a two-call chain, a record with reversed
view fields and an array of views. They reject a missing
branch alternative, a loan from a copied argument, a dropped nested write,
and missing or ambiguous callees. The proof covers direct wrappers that
only prepare arguments and return the call result unchanged. It leaves
general continuations, recursive calls in the exported IR and dynamic
dispatch open.

## Comparison with Blood

The Lean checker accepts a temporary move of `p.a` while a helper's returned
view of `p.b` is live. Blood 0.0.19 and [dev at 4cbc7110](https://github.com/anomalyco/blood/commit/4cbc71107d294cf37efdfdc9732e601125c42008)
accept the direct borrow and reject the helper version. [Blood #1187](https://github.com/anomalyco/blood/issues/1187)
has the reproducer and controls. Both checkers reject moving the borrowed
field itself.

Both also reject overwriting an occupied linear field. [Blood #1184](https://github.com/anomalyco/blood/issues/1184)
tracks the diagnostic that suggests consuming the entire borrowed parameter.

On [dev at 05c5a1ce](https://github.com/anomalyco/blood/commit/05c5a1ce22e43727360824d182130f9f1e2b1394),
`getToken` and `getPlain` have identical exported instructions. Returning a
view of the linear token yields a storage origin for the entire argument
and a forwarded origin for the field. The ordinary token yields just the
field's storage. The exported rows document this difference without
assigning a cause to the caller diagnostic.

[Blood #1218](https://github.com/anomalyco/blood/issues/1218) records a
separate difference between a field assignment and a helper call before a
same-index slice refill.

[Blood #1435](https://github.com/anomalyco/blood/issues/1435) shows a
callback that selects a string using a captured boolean. Blood reports
the boolean as the lender of the string. Moving the selection outside the
callback passes. This rejected program has no accepted graph in the suite.

## Scoped arenas

[Region](Blood/Compiler/Region/Safety.lean) checks a second family of
graphs with scalar arguments and results. A slice belongs to one dynamic
activation of its provider. The concrete model keeps stale pointers after
the provider ends. The finite checker instead invalidates their slots.
[Erasure](Blood/Compiler/Region/Erase.lean) proves agreement, including
when the same site is entered again. A fresh activation cannot revive an
old handle, even if a loop accesses the same temporary on every iteration.

`Verified.live_access` proves that each reachable indexed read has an
initialized index and that the stored slice has the ticket of an active
provider. `Verified.returned` requires an empty provider stack and a scalar
result. The proof covers arbitrary finite paths. It abstracts lengths,
element values, allocation failure and arithmetic traps. [Tests](Tests/Region.lean)
check four exported functions, a cyclic graph and deliberately crossed,
unbalanced and stale provider uses.

## Synchronous callbacks

[Callback](Blood/Compiler/Callback/Link.lean) connects a closure literal
to a call through a dependency slot and to the body that invokes it.
`linked` reconstructs the instructions in both outer graphs. The driver
can invoke its callback any positive number of times, each time passing
the previous result. Every use is a synchronous call. Neither outer
graph can store the closure or return it.

[The frame proof](Blood/Compiler/Callback/Env.lean) shows that each
capture receives the exact value from the corresponding enclosing local,
including when the compiler permutes captures with identical types.
`Verified.sound` in [Safety](Blood/Compiler/Callback/Safety.lean) proves
progress and preservation for every finite execution. The literal uses
the scalar machine, including branches, checked arithmetic and traps.
The current calling convention passes shared scalars to a non-failing
`|u64| -> u64` callback. [Tests](Tests/Callback.lean) exercise six clients
and two drivers, including overflow during the second invocation.

[View callbacks](Blood/Compiler/Callback/View.lean) return a shared string
through the driver. The verifier substitutes the explicit argument and
captured formals into every lender alternative from the literal's graph.
`Verified.view` proves the returned source is live and denotes the same
location in the enclosing caller. The outer signature must cover it.
[Tests](Tests/CallbackView.lean) include eight clients and two drivers.
In `ignoreView`, the compiler lists both inputs. `captured_only` proves that
every execution returning a view selects the second input's lender.

## Deferred linear cleanup

[Cleanup](Blood/Compiler/Cleanup/Safety.lean) checks the instructions
that Blood emits for `defer`, `errdefer` and ordinary consuming calls.
The machine records actual calls and their mask context. A separate
source schedule describes which actions must run on each structured exit.
An explicit trap has no cleanup obligation.

`Verified.instruction` proves that every resource is still present or
already consumed exactly once at every executed instruction.
`Verified.call` resolves the callee and replays its destructuring of a
one-field linear record. `Verified.discharged` proves reverse cleanup
order, balanced saves and restores of the interrupt mask, and exact
accounting across both consumed and returned identities.

[Tests](Tests/Cleanup.lean) use seven callers and one non-failing
destructor. The mixed example consumes both records on failure and
transfers the second to the caller on success. The proof covers the
compiler's mask markers, leaving the runtime interrupt implementation
and fallible destructors outside its scope.

## Ownership at every instruction

[`Ownership.Verified.sound`](Blood/Compiler/Ownership/Safety.lean)
applies at every instruction boundary on every finite path through a
certified graph. A path may visit the same block any number of times.
The [machine](Blood/Compiler/Ownership/Machine.lean) runs the actual
projected operations with a store, a stack of saved mask registers
and a history of consuming calls. The [checker](Blood/Compiler/Ownership/Check.lean)
uses a finite flow certificate. Its search budget does not bound execution.

For example, [`drain`](bridge/ownership_tests.blood) writes a score in
a loop, returns a view of the adjacent name and defers destruction of
a ticket. [`every_iteration`](Tests/Ownership/Executions.lean) proves
that the name slot keeps the same owner at every point, even inside the
loop and during cleanup. The general theorem gives the following guarantees.

* A [direct loan](Blood/Compiler/Ownership/Continuity.lean) traces back
  to an instruction that borrowed its current anchor. No intervening
  instruction has written that slot. A [refill](Blood/Compiler/Ownership/Revocation.lean)
  cannot revive the old loan, even inside a package. Forwarded handles
  refer to loans supplied by the caller.
* Every incoming owner occurs exactly once across live slots and
  [consumed identities](Blood/Compiler/Ownership/Consumption.lean).
  This includes partially moved inputs while fields are empty.
* The [access trace](Blood/Compiler/Ownership/Protection.lean) stays
  within the read and write summaries under any index valuations.
  Shared parameter cells and retained slots disjoint from the declared
  changes keep their original ownership contents.
* The next instruction can execute, all enabled branches can transfer,
  the graph explicitly traps, or a [structured exit](Blood/Compiler/Ownership/Exits.lean)
  discharges its obligations. Both returns and declared failures restore
  borrowed inputs, reconcile the payload and cleanup order, and close the
  mask stack. Each returned view has a surviving declared source. Blood
  can describe a read-only result with a mutable origin on a mutable
  parameter. [The rule](Blood/Compiler/Ownership/Origins.lean) requires
  actual storage in that parameter and excludes forwarded handles.

[Kernel tests](Tests/Ownership/Examples.lean) cover 50 original standalone
bodies, seven earlier cleanup callers and nine new callers sharing one
destructor. [Negative tests](Tests/Ownership/Controls.lean) separate
static rejections from failures that need execution or exit checks.
The [path evaluator](Blood/Compiler/Ownership/Replay.lean) also witnesses
specific branches, output registers and destructor orders.

This theorem concerns the projected graph. It assumes the input layout
and represents contents by scalar availability, owner identity or loan
source. It explores both sides of a branch and makes no termination claim.
Cleanup schedules are supplied separately. Consuming calls use the
one-field non-failing destructor fragment. The theorem excludes arbitrary
aliasing between formals, mutable references as values, concurrency,
runtime interrupts and the source and machine-code translations.

## Scoped workers

In [Blood's ownership probe](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/own/probes_tests.blood#L430-L437),
cancelling a task consumes its handle. The worker can still read the
parent's locals until the matching scope exits.
[The decoder](Blood/Compiler/Scope/Decode.lean) resolves the frame and task
types, call slots, closure inputs and worker bodies in six such parent graphs.

[`Verified.cut`](Blood/Compiler/Scope/Safety.lean) proves that at every
parent action boundary, every outstanding worker's shared words are still
initialized with their original values. `Verified.after_cancel` retains
the worker and consumes its handle. Joining an inner frame leaves the
outer loans in place. [`Safe.resume_worker`](Blood/Compiler/Scope/Worker.lean)
allows any finite number of worker steps at any such cut and proves the
same result as an uninterrupted execution on the original inputs.
`Verified.closed` requires all frames and jobs to have gone at return.

[Tests](Tests/Scope.lean) cover eight worker bodies, shared captures,
separate frames, disjoint writes and rejected changes to the protocol.
The model covers straight-line parents and read-only scalar workers. It
assumes a join waits for that frame's workers. The scheduler, fairness and
termination remain open. [Runtime tests](bridge/scope) exercise real
`scope` syntax in the deterministic VM and native task pool.

## Scope

The standalone models use Lean terms. The original summary checker validates
supplied claims for all functions, including mutually recursive ones. Origin
claims list exact parameter paths and may include extra alternatives. Write
claims may also cover whole ancestors. The compiler bridge separately checks
a projection of actual graphs. The transactional routines above cover
part of type inference. Full inference and elaboration remain open.

The exported ownership semantics explores both outcomes of a branch and
abstracts scalar data, arithmetic traps and text contents. It requires a
fixed set of direct slots with disjoint owners. The checker accepts only a subset of the
schema. It handles declared failures with owned payloads and owned
returns. General calls and indirect storage remain outside the checker.
Scoped arenas use the separate lifetime checker above.
The emitter and
extractor remain in the [trust boundary](bridge/README.md#trust-boundary).

View functions share an arity, only borrow and forward, and return one view.
The caller has one record with distinct top-level bindings and no aliasing
between sibling fields. Arguments can refer to the same path. A finite caller
schedule tracks one returned view, with scope exits given explicitly.
The theorem assumes a successful initial borrow and covers writes to existing
paths. It doesn't prove termination or that every path exists.

The move fragment uses explicit consumption. The graph accepts multiple
pre-existing holders and a fixed assignment of lender paths to each one.
The move fragment excludes destructors, indexed moves and concurrency.
The combined checker includes cleanup. Scoped tasks still use their own semantics.
