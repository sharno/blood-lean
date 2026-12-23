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

The second group shares a single Blood source and definition order. A
`LINK` record contains the definition ordinal, the dependency slot table
and the graph. The probe visits definitions in source order and appends
the current one after collecting its environment. The exporter uses that
environment's definition count for the current ordinal. Direct calls
carry the operation's summary from `oracle.summaries[op_sig_idx[oi]]`.
The call fragment excludes type arguments and evidence arguments.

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
lake test
```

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

## Trust boundary

The compiler supplies the graph and the claims. The Blood helper and Go
renderer are trusted to transcribe the selected data. The proofs apply to
the resulting Lean terms. The projection omits source positions, text
contents, nominal declarations, backend plans, drop timing and facts outside
the selected rows. The bridge does not prove that Blood produced the
right graph for a source file or emitted equivalent machine code.
