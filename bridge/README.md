# Reproducing the compiler fixtures

[lean_export_tests.blood](lean_export_tests.blood) runs in the upstream
`blood.own` compiler test batch. It uses Blood's [closed-slot probe
harness](https://github.com/anomalyco/blood/blob/05c5a1ce22e43727360824d182130f9f1e2b1394/compiler/own/probes_tests.blood#L60-L66)
to parse, resolve and check each example with the harness's small prelude.
It then calls `check_body_full` and exports data from the resulting
`CheckedBody`. The projection includes type nodes, projection types, block
instructions, access modes, control edges, failure slot paths and selected
`FactsSig` rows. Failure number zero is reserved for success. A raise
references a one-based row of `header.fails`.
For unsigned arithmetic it resolves the instruction's trap bit together
with the function's overflow mode. A checked instruction takes priority
inside a wrapping function.
The two inputs `getPlain` and `getToken` differ in the linearity of the token
declaration. That declaration itself lives outside the exported body.
For record construction the exporter resolves the declared shared-view
fields in the signature table and translates their types to body ordinals.
This projection currently supports non-generic views of text and nominal
types in ordinary records. Unresolved field types reject the export.

The type-node exporter also runs the compiler's `ty_test_matrix` at
offsets 0 and 3, with different paths for the same nominal argument
positions. The `--types` projection includes `ty_children`, `ty_stored`,
`ty_kid`, `ty_with_children` and every `ty_step` with each view policy.
The response lists omit only `Differ`. Lean regenerates the complete
lists of successes, including column numbers, to test those omissions.
From the repository root, reproduce the checked file with

```sh
go run bridge/export.go "$BLOOD" --types | cmp Tests/Types/Fixtures.lean -
```

Here `BLOOD` names a local checkout with the pinned commit available.

The [ownership probes](ownership_tests.blood) compile nine callers with
one shared linear record and one destructor. The exporter keeps their
definition and dependency slots in a single program, together with the
ordinary body, effect and origin tables. Lean [checks the callers](../Tests/Ownership/Examples.lean)
against separately specified cleanup schedules. The projection still
depends on Blood's checked graph and the test harness.

```sh
go run bridge/export.go "$BLOOD" --ownership | cmp Tests/Ownership/Fixtures.lean -
lake build Tests.Ownership.Executions Tests.Ownership.Controls
```

The [BIR probes](bir_tests.blood) compile twelve separate functions,
plan the checked body, scan references, and call the library linker and
`write_module`. The two basic examples are followed by the same
[probe records](../Tests/Exports/probes.txt) that the scalar batch
proof checks against the original source. The closed probe returns the environment preceding the
selected definition. A sentinel makes the completed definition table
available to the linker. The probe uses in-memory instance identities,
an empty host plan and the x86-64 Linux target. Blood's `decode_version`
provides a separate smoke test. Go preserves the hex payload verbatim.

```sh
go run bridge/export.go "$BLOOD" --bir | cmp Tests/BIR/Wire/Modules.hex -
lake build Tests.BIR.Wire.Controls Tests.BIR.Wire.Mutations
lake build Tests.BIR.Scalar.Basic Tests.BIR.Scalar.Exports Tests.BIR.Scalar.Optimizations
```

The [vacancy probes](vacancies_tests.blood) run the closed compiler harness
and export both accepting and rejecting examples of indexed linear stores.
Each snapshot includes the paths, temporary value names, reachable blocks,
successor labels, indexed consuming uses with their guard loans, and indexed
linear stores. The proposed incoming rows and observed answers are separate
fields. The probes check that no indexed take shares an operation with a
store in this corpus. The projection omits operations in unreachable blocks
and those without an indexed vacancy effect.

The paired `NUMBERS` record keeps all operations in their flat ordinal order,
including unknown results and instructions with no identity effect. It also
exports integer formats, local and temporary type ids, mutable uses, block
parameters, cyclic writes and the observed local name table. A missing or
misordered pair fails generation. The identity replay projects the two
sweeps in `compiler/own/mode/solve.blood`. It checks the final columns
independently of the number of iterations taken by the other mode lattices.

```sh
go run bridge/export.go "$BLOOD" --vacancies | cmp Tests/Vacancies/Fixtures.lean -
lake build Tests.Vacancies.Cross Tests.Numbers.Controls
```

Lean resolves the original places and checks the exported rows against
every outgoing edge. A second check finds a path for each reported answer,
including a concrete occupied alternative for every refusal. It treats all
CFG edges as possible. The test suite checks that a plausible but overly
conservative row passes inclusion and fails the witness check.

The [store probes](stores_tests.blood) take six of the [same source
programs](refill_cases.blood) through `check_body_full`, `plan_cfg`,
`emit_bir`, `verify_fn` and `verify_bir_own` with the upstream test
environment `gate_env`. They add one ordinary element and one direct
linear field. The export preserves each indexed CFG decision, all slot
types, the linearity table and every BIR store, including the register,
projection bounds and ownership annotation. The full verifier's error
is projected onto its location and rule. An unsupported error or note
fails generation. Lean checks the register correspondence and compares
the isolated guard against all eight full-verifier results.

```sh
go run bridge/export.go "$BLOOD" --stores | cmp Tests/BIR/Stores/Fixtures.lean -
lake build Tests.BIR.Stores.Controls
```

[`inference_tests.blood`](inference_tests.blood) runs in `blood.check`.
It creates six variables with the upstream interner and exports both
sides of each `union_vars` call. Each snapshot includes the slot, rank,
undo, mark, type ID and origin columns. The probes use slot expectations
at expression sites. Two stacks are reversed at export to put the
newest entry first. Lean checks the full result of each call, then
compares the two rollback results to the next observed states. The
`OCCURS` probes also export the type nodes, generation, stamp vector
and work queue on both successful and unsuccessful searches. Shared
tuples, cyclic inputs, a missing child, generation wrap and a binding
under an open mark exercise the queue and its fast paths. Both the
ownership and inference probes use [the same type encoder](type_rows.blood).
The `BIND` rows record both sides of a call to `bind_var`, including the
resolved IDs in any diagnostic. Lean checks the rank bound using class
populations and verifies the original argument names before replay.
The `UNIFY` probes use the upstream `tfx_unify` harness with an empty
signature environment. They include all three diagnostics after a
successful earlier sibling, a shared tuple graph, all three comparison
policies, an outer mark, a missing ID and the identical-ID fast path.

```sh
go run bridge/export.go "$BLOOD" --inference | cmp Tests/Infer/Fixtures.lean -
lake build Tests.Infer.Union.Cross Tests.Infer.Occurs.Cross Tests.Infer.Bind.Cross
lake build Tests.Infer.Unify.Controls Tests.Infer.Unify.Cross
```

[`interner_tests.blood`](interner_tests.blood) runs in the IR namespace.
It exports a hash example for every type constructor and eight calls to
`intern_borrowed` on the same cache. The calls include an external
duplicate, a linear miss, promotion on a hit, external appends, growth
on insertion and two shrinks. The exported output includes every empty
bucket as well as the actual cached hashes and the indexed count.

```sh
go run bridge/export.go "$BLOOD" --intern | cmp Tests/Infer/Intern/Fixtures.lean -
lake build Tests.Infer.Intern.Replay
```

`REGION` bodies use the compiler test prelude for `std.slice.new`. The
export retains provider entry, exit, slice allocation and index registers.
Lean checks them separately with the scoped arena verifier.

The linked group shares a single Blood source and definition order. A
`LINK` record contains the definition ordinal, the dependency slot table
and the graph. The probe visits definitions in source order and appends
the current one after collecting its environment. The exporter uses that
environment's definition count for the current ordinal. Direct calls
carry the operation's summary from `oracle.summaries[op_sig_idx[oi]]`.
The call fragment excludes type arguments and evidence arguments.

`CALLBACK` and `VIEWCALL` each use a separate shared program. They carry the closure
signature, the ordered capture sites, local invocations, and the table of
literal bodies. The probe calls Blood's `check_closure_input_ordered` and
checks each resulting graph. Both the original local ordinals and the
remapping are kept so Lean can check their agreement.

The `CLEAN` group exports a linear destructor and callers in one slot
environment, including `UnwindBegin` and `UnwindEnd` instructions. The
exporter resolves the first argument's nominal declaration, requires a
non-generic linear record and emits every field type. The verifier checks
the destructor's projections and matches each call to that declaration.

`TASK` reuses the compiler's named ownership probe environment. It
records the resolved roles of the frame, handle and three task operations.
The probe supplies stub declarations. Lean gives the operations their
protocol semantics. To exercise the actual library separately, run

```sh
cd bridge/scope
blood check && blood lint
blood test vm_tests.blood --engine vm
blood test pool_tests.blood --engine native
```

From the Lean repository root, use a local clone of
[Blood](https://github.com/anomalyco/blood) containing revision
`05c5a1ce22e43727360824d182130f9f1e2b1394`. The generator uses `git archive`
in a temporary directory and leaves the original clone untouched. It needs
Go 1.24 or later, Git, tar and a working Blood bootstrap compiler on PATH.
Tested with Blood 0.0.19 (`54f5e63e`).

```sh
go test bridge/export.go bridge/export_test.go
go vet bridge/export.go bridge/export_test.go
go run bridge/export.go "$HOME/src-sharno/blood" > /tmp/blood-fixtures.lean
diff -u Tests/Fixtures.lean /tmp/blood-fixtures.lean
go run bridge/export.go "$HOME/src-sharno/blood" --paths > /tmp/blood-paths.lean
diff -u Tests/Own/Fixtures.lean /tmp/blood-paths.lean
lake test
```

The same harness emits a `PATH` record for every checked graph,
including inner closure graphs. The `--paths` output contains the
top-level and child ids, stored address columns, final Euler timestamps,
CFG path rows before and after `check_body_full`, CFG-to-ownership map
and concrete place bindings.
[Lean](../Tests/Own/Checked.lean) checks the timestamps by replaying
the traversal from blank marks. It separately checks the mappings.
[Interning](../Tests/Own/Intern.lean) uses the initial CFG paths and
checks the full mapping again after all the exported keys are available.
[The source replay](../Tests/Own/Decisions.lean) builds the same tables
through the checked initialization and insertion routines, then runs
the checked traversal and both query functions.

## Independent proof check

Run these commands from the repository root with Go 1.24 or later and
the pinned Lean toolchain. No Blood checkout is needed for this step.

```sh
go test ./...
go vet ./...
go run ./bridge/certify proofs
```

The command builds, runs tests and lint, and replays both libraries with
`leanchecker`. It checks the list of replayed modules and the modules
imported by [Audit.lean](certify/Audit.lean) against every source under
`Blood` and `Tests`, including the two library roots. An abandoned source
or an extra compiled module fails the check. For a stale object after a
rename, run `lake clean` and build again.

The audit collects transitive axioms for every declaration defined in
these modules, including generated definitions, and permits only
`propext`, `Quot.sound` and `Classical.choice`. It exports every theorem
by its Lean name, including private declarations, along with the
dependencies needed to check them. The independent kernel must reject
the same export when `Classical.choice` is withheld. With all three axioms
permitted it must check the export, print back each requested theorem
in order and report success. This follows [Blood Oath's independent
kernel check](https://github.com/komplexkonjugat/blood-oath/blob/v0.6.0/lean/README.md#independent-kernel-check).

Standard output is a single JSON record on success. The two theorem
counts include generated lemmas. The independent count includes imported
dependencies and can omit project definitions unused by any theorem.
Neither count measures the fraction of the Blood compiler covered.
The Lean environment, export and driver still determine what is submitted
to the independent checker.

## Native comparison

After `lake test`, run the following from the repository root.

```sh
LEAN_PATH="$PWD/.lake/build/lib/lean" lean --run bridge/Compare.lean
```

[Compare.lean](Compare.lean) checks that the 20 definitions read from the
compiler probe match the typed source printer. It runs their graphs in
the Lean machine, then builds a
temporary Blood package with assertions for each computed value. It checks
the native test runner's JSON for every named test and each expected trap
code. The temporary package is removed on exit. These comparisons are
conformance tests. The proof of `Machine.sound` uses no native test results.

The command preserves the host toolchain on PATH. On macOS, running
`lake env` can select Lean's bundled Clang and linker. Blood 0.0.19 can
then miss the macOS SDK. The fix is in [Blood #465](https://github.com/anomalyco/blood/pull/465).
Pass an absolute Blood executable path after `Compare.lean` to select
a different compiler.

[Fixtures.lean](../Tests/Fixtures.lean) contains first-order constructor
data. Lean elaborates it against [Schema.lean](../Blood/Compiler/Schema.lean).
The exporter refuses unsupported constructors, nonempty block parameter
lists and edge arguments. The test suite checks the number of bodies and
rechecks the claims, including negative controls with modified summaries.

## LLVM definitions

Build the pinned Blood revision and its own standard store in a temporary
directory. Run from the root of this repository with Blood 0.0.19 on PATH.

```sh
work="$(mktemp -d)"
mkdir "$work/compiler"
git -C "$HOME/src-sharno/blood" archive 05c5a1ce22e43727360824d182130f9f1e2b1394 |
  tar -x -C "$work/compiler"
(
  cd "$work/compiler" &&
  blood load --stage-only . &&
  blood build --dev blood.drive.main -o "$work/blood-dev" &&
  BLOOD_STD_STORE=0 "$work/blood-dev" build --std-store "$work/std-store" &&
  rm -rf "$work/compiler/.blood" # about 3 GB; the later steps don't use it
)
go test bridge/ir/*.go
(cd bridge/ir/decode && go test *.go)
BLOOD_STD_STORE="$work/std-store" go run bridge/ir/extract.go "$work/blood-dev" > "$work/functions.ll"
cmp bridge/ir/functions.ll "$work/functions.ll"
go run bridge/ir/decode/main.go < "$work/functions.ll" > "$work/Emitted.lean"
cmp Tests/Emitted.lean "$work/Emitted.lean"
lake test
```

[The extractor](ir/extract.go) takes every named export in the input,
requires a single full internal definition, and sorts by function name.
[The decoder](ir/decode/main.go) generates a proposal for the typed LLVM
syntax. The [kernel checks](../Tests/LLVMText.lean) the printed form
against the original definition bytes. Repeating this on
[dev at e7dca729](https://github.com/anomalyco/blood/commit/e7dca729e184ff7cf081346f13fbd16dc12f0967)
produced the same LLVM bytes, 50 standalone bodies, four scoped arena
bodies, 21 linked declarations, 18 callback declarations with 14
inner graphs, eight cleanup declarations and six scope graphs with
eight worker bodies.

## Validate a new file

With the bootstrap on PATH and the compiler and store from the previous
section, run the following from the Lean repository root.

```sh
lake build
BLOOD_STD_STORE="$work/std-store" LEAN_PATH="$PWD/.lake/build/lib/lean" \
  lean --run bridge/Validate.lean Tests/Exports/exports.blood \
  "$work/certificate" "$HOME/src-sharno/blood" "$work/blood-dev"
diff -r Tests/Exports "$work/certificate"
lake env lean "$work/certificate/Proof.lean"
```

The [driver](Validate.lean) refuses to overwrite a directory. It reads the
exports once, compiles the package to LLVM and runs the graph probes in
the pinned source archive. It then asks Lean to validate both outputs.
The last command replays the result independently of Blood and Go.
An unsuccessful run can leave intermediate files for diagnosis. Check
the exit status or replay the proof before trusting a result.
Delete `$work` when you are done with this revision.

Replace the first argument with a file like this one, including the
newline at EOF. Skip the comparison with the example when doing so.

```blood
namespace probe;
@export("gap") pub fn gap(x: u64, y: u64) -> u64 { if x > y { x - y } else { y - x } }
@overflow(wrap)
@export("triple") pub fn triple(x: u64) -> u64 { x * 3u64 }
@export("ahead") pub fn ahead(xs: [u64], i: u64) -> u64 { xs[i + 1u64] }
```

The [reader](../Blood/Scalar/Read.lean) accepts the three signatures shown
above. Use unique alphanumeric names starting with a lowercase letter
and reserve `main` for the driver. Each export occupies one line and
requires the exact printed spacing. Parenthesize nested binary operators
and nested conditionals used as operands. Literals use the `u64` suffix.
The supported operators are `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`,
`<<`, `>>` and `if a > b { c } else { d }`. The reader and both compilers
must accept the file. The generated proof uses 128 ownership search
steps, 32 graph blocks and 64 target blocks. Unsupported lowerings and
exhausted budgets fail certification.

## Verifier source

[witness.blood](upstream/witness.blood) is the complete upstream file
under [its MIT license](upstream/LICENSE). To check the copy and run the
upstream tests with the bootstrap compiler, set `work` to an unpacked
archive of the revision above and run

```sh
cmp bridge/upstream/LICENSE "$work/LICENSE"
cmp bridge/upstream/witness.blood "$work/compiler/prove/witness.blood"
cmp bridge/upstream/kernel.blood "$work/compiler/prove/kernel.blood"
cmp bridge/upstream/place_overlap.blood "$work/compiler/ir/place_overlap.blood"
sed -n '1,118p' "$work/compiler/own/types/paths.blood" | cmp bridge/upstream/own_paths.blood -
sed -n '1,318p' "$work/compiler/own/sig/paths.blood" | cmp bridge/upstream/sig_paths.blood -
sed -n '111,125p' "$work/compiler/own/sig/ceiling.blood" | cmp bridge/upstream/sig_prefix.blood -
sed -n '69,112p' "$work/compiler/own/flow/slots.blood" | cmp bridge/upstream/flow_slots.blood -
sed -n '113,166p' "$work/compiler/own/flow/solve.blood" | cmp bridge/upstream/flow_join.blood -
sed -n '155,179p' "$work/compiler/own/flow/step.blood" | cmp bridge/upstream/flow_refill.blood -
sed -n '1074,1088p' "$work/compiler/bir/types.blood" | cmp bridge/upstream/bir_place_ty.blood -
sed -n '96p' "$work/compiler/prove/verify_bir_own.blood" | cmp bridge/upstream/bir_own_fail.blood -
sed -n '151,183p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_trail.blood -
sed -n '198,269p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_find.blood -
sed -n '274,310p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_occurs.blood -
sed -n '316,361p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_union.blood -
sed -n '364,382p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_bind.blood -
sed -n '269,269p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/ty_ix_new.blood -
sed -n '271,287p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/ty_ix_place.blood -
sed -n '317,321p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/ty_ix_find_linear.blood -
sed -n '323,337p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/ty_ix_probe.blood -
sed -n '201,201p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/ty_ix_limit.blood -
sed -n '289,295p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/ty_ix_grow.blood -
sed -n '299,315p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/ty_ix_sync.blood -
sed -n '339,344p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/ty_ix_record_hashed.blood -
sed -n '419,433p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/ty_ix_intern_borrowed.blood -
sed -n '4,4p' "$work/compiler/check/sig/type.blood" | cmp bridge/upstream/sig_type_gap.blood -
sed -n '355,393p' "$work/compiler/check/sig/type.blood" | cmp bridge/upstream/sig_type_size_ok_with.blood -
sed -n '395,397p' "$work/compiler/check/sig/type.blood" | cmp bridge/upstream/sig_type_rows_fit.blood -
sed -n '505,509p' "$work/compiler/check/sig/type.blood" | cmp bridge/upstream/sig_type_intern_with.blood -
sed -n '55,63p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_origin_site.blood -
sed -n '186,195p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_fresh.blood -
sed -n '198,198p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_ty_of.blood -
sed -n '238,240p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_origin_of.blood -
sed -n '387,401p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_strip_view.blood -
sed -n '791,793p' "$work/compiler/ir/sig.blood" | cmp bridge/upstream/sig_count.blood -
sed -n '909,915p' "$work/compiler/ir/sig.blood" | cmp bridge/upstream/sig_hop.blood -
sed -n '920,928p' "$work/compiler/ir/sig.blood" | cmp bridge/upstream/sig_walk.blood -
sed -n '935,937p' "$work/compiler/ir/sig.blood" | cmp bridge/upstream/row_at.blood -
sed -n '405,412p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_same_nominal.blood -
sed -n '414,420p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_binders_same.blood -
sed -n '431,435p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_memoize_pair.blood -
sed -n '440,443p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_same_read.blood -
sed -n '445,473p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_same_read_at.blood -
sed -n '475,477p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_same_read_all_at.blood -
sed -n '479,481p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_unify_list.blood -
sed -n '483,485p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_unify_params.blood -
sed -n '487,505p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_unify_concrete.blood -
sed -n '507,542p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_unify_go.blood -
sed -n '545,555p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/infer_unify.blood -
sed -n '581p;2683,2685p;10418,10424p' "$work/compiler/prove/verify_bir_own.blood" | cmp bridge/upstream/bir_store_guard.blood -
sed -n '107,154p' "$work/compiler/own/flow/sources.blood" | cmp bridge/upstream/flow_sources.blood -
sed -n '270,289p' "$work/compiler/own/flow.blood" | cmp bridge/upstream/flow_formals.blood -
sed -n '454,464p' "$work/compiler/own/types.blood" | cmp bridge/upstream/flow_handles.blood -
sed -n '421,425p' "$work/compiler/own/types/queries.blood" | cmp bridge/upstream/flow_queries.blood -
sed -n '1,21p' "$work/compiler/ir/facts.blood" | cmp bridge/upstream/path_step.blood -
sed -n '128,194p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/type_step.blood -
sed -n '565,631p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/type_children.blood -
sed -n '19,34p' "$work/compiler/check/types/infer.blood" | cmp bridge/upstream/type_rel.blood -
sed -n '18,27p' "$work/compiler/ir/ty.blood" | cmp bridge/upstream/type_builtin.blood -
sed -n '382,400p' "$work/compiler/prove/kernel/propagate.blood" | cmp bridge/upstream/signed_mul_span.blood -
cmp bridge/upstream/grammar.blood "$work/compiler/syntax/parse/expr/grammar.blood"
(cd "$work" && blood test compiler/prove/witness_tests.blood --engine native)
(cd "$work" && blood test compiler/own/place_overlap_tests.blood --engine vm)
(cd "$work" && blood test compiler/own/place_overlap_tests.blood --engine native)
(cd "$work" && blood test compiler/own/sig_widen_tests.blood -k sg_path_subsumed -k sg_canonicalize --engine vm)
(cd "$work" && blood test compiler/own/sig_widen_tests.blood -k sg_path_subsumed -k sg_canonicalize --engine native)
lake build Tests.WitnessSource Tests.Kernel.Coverage Tests.Overlap.Bridge Tests.Own.Decisions
lake build Tests.Signature.Library Tests.Signature.Lookup
lake build Tests.Types.Linked Tests.Types.Copy
```

The [source theorem](../Tests/WitnessSource.lean) checks the complete file
independently of the compiler bridge or LLVM extraction.

Run the arithmetic, width-tagged span, constraint and graph cases on both Blood engines in the
unpacked archive, with `work` set as in the preceding example.

```sh
for suite in signed stamped constraints graphs; do
  src="compiler/prove/lean_${suite}_tests.blood"
  cp "bridge/${suite}_tests.blood" "$work/$src" || exit 1
  (
    cd "$work" &&
    blood check "$src" && blood lint "$src" &&
    blood test "$src" --engine vm &&
    blood test "$src" --engine native
  ) || exit 1
done
(
  cd "$work" &&
  blood test compiler/prove/verify_bir_domain_xfer_tests.blood --engine native
)
lake build Tests.Signed Tests.Kernel.Limits Tests.Stamped
```

## Trust boundary

For `--bir`, Lean checks the [binary payload](../Blood/Compiler/BIR/Wire/Module.lean)
directly against its own version 30 format. It also checks the supplied
name against the corresponding entry name. The association with a
particular compiler build and source invocation still depends on the
harness and transport. Ordinary checked-body projections below have a
different trust boundary.

The compiler supplies the graph and the claims. The Blood helper and Go
renderer are trusted to transcribe the selected data. The proofs apply to
the resulting Lean terms. The projection omits source positions, text
contents, nominal declarations, backend plans, drop timing and facts outside
the selected rows. For the original [20 scalar functions](../Tests/Translation.lean)
and [ten more](../Tests/Exports/Proof.lean), the proofs compare the source,
checked graph and internal LLVM semantics for all inputs. The compiler invocation, extraction
of the selected definitions, LLVM implementation and actual machine code
remain outside the proof.

The [general validator](../Blood/Scalar/Validate.lean) has no fixture
names in its implementation. It checks any triple represented in the
supported languages. A successful check guarantees agreement on every
input even when the emitted target has eliminated guards. It may reject
equivalent output with a different residual plan.
