// Export checks the compiler test transcript and renders the supported rows as
// data for Lean. The compiler test runs in a fresh archive of the pinned revision.
package main

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"unicode/utf8"
)

const revision = "05c5a1ce22e43727360824d182130f9f1e2b1394"
const helper = "lean_export_tests.blood"

var row = regexp.MustCompile("^([A-Z]+) ([a-z][A-Za-z0-9]*) (⟨[⟨⟩,.()a-zA-Z0-9 \\[\\]]+⟩)$")

func parseRow(line string) (string, string, error) {
	match := row.FindStringSubmatch(strings.TrimSpace(line))
	if match == nil || strings.Contains(line, ".unsupported") {
		return "", "", fmt.Errorf("unrepresentable compiler row %q", line)
	}
	return match[2], match[3], nil
}

type group struct {
	tag, name, typ, item, description string
}

func renderPaths(transcript string) ([]byte, error) {
	return renderSet(transcript, "Own.Export", "Own.Fixtures",
		group{"PATH", "tables", "Export", "Ownership paths", "Inputs, mappings and interval stamps in compiler order"},
	)
}

func renderVacancies(transcript string) ([]byte, error) {
	// The second projection supplies the operations behind the first one's
	// value names. Never zip an incomplete or reordered pair of batches.
	var graphs, inputs []string
	for line := range strings.Lines(transcript) {
		tag, rest, _ := strings.Cut(line, " ")
		name, _, _ := strings.Cut(rest, " ")
		switch tag {
		case "VACANCY":
			graphs = append(graphs, name+"Inputs")
		case "NUMBERS":
			inputs = append(inputs, name)
		}
	}
	if !slices.Equal(graphs, inputs) {
		return nil, fmt.Errorf("vacancy and numbering projections differ: %v and %v", graphs, inputs)
	}
	return renderSet(transcript, "Own.Vacancies.Export", "Own.Vacancies.Fixtures",
		group{"VACANCY", "graphs", "Snapshot", "Flow graph", "Indexed takes, stores and incoming rows"},
		group{"NUMBERS", "inputs", "Numbers.Input", "Value numbering inputs", "Numbering inputs in the same graph order"},
	)
}

func renderStores(transcript string) ([]byte, error) {
	return renderSet(transcript, "BIR.Stores.Model", "BIR.Stores.Fixtures",
		group{"STORES", "snapshots", "Snapshot", "Lowered stores", "BIR judge results in probe order"},
	)
}

func renderInference(transcript string) ([]byte, error) {
	calls := []group{
		{"UNION", "unions", "Sample", "Inference union", "Calls to union_vars in execution order"},
		{"OCCURS", "searches", "Occurs.Sample", "Occurrence search", "Calls to occurs with all scratch fields"},
		{"BIND", "bindings", "BindingSample", "Variable binding", "Calls to bind_var including failures"},
		{"UNIFY", "equations", "Unify.Sample", "Unification", "Calls to unify including the transaction state"},
	}
	for _, call := range calls {
		if !strings.Contains("\n"+transcript, "\n"+call.tag+" ") {
			return nil, fmt.Errorf("missing %s rows in inference output", call.tag)
		}
	}
	return renderSet(transcript, "Infer.Samples", "Infer.Fixtures", calls[0], calls[1:]...)
}

func renderIntern(transcript string) ([]byte, error) {
	if !strings.Contains("\n"+transcript, "\nHASHES ") {
		return nil, fmt.Errorf("missing structural hash observations")
	}
	return renderSet(transcript, "Infer.Intern.Sample", "Infer.Intern.Fixtures",
		group{"INTERN", "calls", "Sample", "Borrowed interning", "Consecutive calls with shared cache state"},
		group{"HASHES", "vectors", "HashVector", "Structural hashes", "Rows and native word hashes"},
	)
}

func renderTypes(transcript string) ([]byte, error) {
	return renderSet(transcript, "Types.Matrix", "Types.Fixtures",
		group{"TYPES", "matrices", "Matrix", "Compiler responses", "Type comparison matrices"},
	)
}

// Hex is only the transport through the test runner. Lean independently
// decodes the raw module, including the name that binds it to a source.
var wireLine = regexp.MustCompile(`^BIR [a-z][A-Za-z0-9]* (?:[0-9a-f]{2})+$`)

func renderWire(transcript string) ([]byte, error) {
	var out bytes.Buffer
	for line := range strings.Lines(transcript) {
		if !strings.HasPrefix(line, "BIR ") {
			continue
		}
		record := strings.TrimSuffix(line, "\n")
		if !wireLine.MatchString(record) {
			return nil, fmt.Errorf("malformed BIR transport")
		}
		fmt.Fprintln(&out, strings.TrimPrefix(record, "BIR "))
	}
	if out.Len() == 0 {
		return nil, fmt.Errorf("missing BIR modules")
	}
	return out.Bytes(), nil
}

func renderOwnership(transcript string) ([]byte, error) {
	return renderSet(transcript, "Schema", "Ownership.Fixtures",
		group{"UNIFIED", "program", "ResourceProc", "Ownership graph", "Linked declarations sharing one destructor"},
	)
}

func render(transcript string) ([]byte, error) {
	return renderSet(transcript, "Schema", "Fixtures",
		group{"LEAN", "bodies", "Body", "Checked body", "Standalone checked bodies"},
		group{"REGION", "regions", "Body", "Checked arena body", "Bodies with scoped arena allocations"},
		group{"LINK", "linked", "Decl", "Linked declaration", "Functions from one shared resolver environment"},
		group{"CALLBACK", "callbacks", "Procedure", "Callback declaration", "Linked callers and callbacks with their literal graphs"},
		group{"VIEWCALL", "readers", "Procedure", "View callback", "Linked callers and callbacks returning views"},
		group{"CLEAN", "cleanups", "ResourceProc", "Linear cleanup", "Cleanup functions and the common linear record"},
		group{"TASK", "scopes", "ScopedProc", "Scoped parent", "Task scope probes with checked worker graphs"},
	)
}

func renderSet(transcript, module, namespace string, primary group, others ...group) ([]byte, error) {
	groups := append([]group{primary}, others...)
	var out bytes.Buffer
	fmt.Fprintf(&out, "import Blood.Compiler.%s\n\n-- Generated by bridge/export.go from anomalyco/blood@%s\n", module, revision)
	fmt.Fprintf(&out, "namespace Blood.Compiler.%s\n", namespace)
	names := make(map[string][]string)
	for line := range strings.Lines(transcript) {
		tag, _, _ := strings.Cut(line, " ")
		index := slices.IndexFunc(groups, func(g group) bool { return tag == g.tag })
		if index < 0 {
			continue
		}
		name, term, err := parseRow(line)
		if err != nil {
			return nil, err
		}
		g := groups[index]
		names[tag] = append(names[tag], name)
		fmt.Fprintf(&out, "\n/-- %s for %s. -/\ndef %s : %s :=\n", g.item, name, name, g.typ)
		// Wrapping at a comma never separates a constructor from its arguments.
		parts := strings.Split(term, ", ")
		column := 2
		out.WriteString("  ")
		for i, part := range parts {
			if i > 0 {
				if column+utf8.RuneCountInString(part) > 94 {
					out.WriteString(",\n    ")
					column = 4
				} else {
					out.WriteString(", ")
					column += 2
				}
			}
			out.WriteString(part)
			column += utf8.RuneCountInString(part)
		}
		out.WriteByte('\n')
	}
	if len(names[primary.tag]) == 0 {
		return nil, fmt.Errorf("missing export rows in compiler output\n%s", transcript)
	}
	for _, g := range groups {
		fmt.Fprintf(&out, "\n/-- %s. -/\ndef %s : List %s :=\n", g.description, g.name, g.typ)
		writeList(&out, names[g.tag])
	}
	fmt.Fprintf(&out, "\nend Blood.Compiler.%s\n", namespace)
	return out.Bytes(), nil
}

func writeList(out *bytes.Buffer, names []string) {
	out.WriteString("  [")
	for i, name := range names {
		switch {
		case i == 0:
		case i%6 == 0:
			out.WriteString(",\n   ")
		default:
			out.WriteString(", ")
		}
		out.WriteString(name)
	}
	out.WriteString("]\n")
}

func run(dir, command string, args ...string) (string, error) {
	cmd := exec.Command(command, args...)
	cmd.Dir = dir
	data, err := cmd.CombinedOutput()
	if err != nil {
		return "", fmt.Errorf("%s %v failed: %w\n%s", command, args, err, data)
	}
	return string(data), nil
}

type harness struct {
	target string
	code   []byte
	decode func(string) ([]byte, error)
}

func ownership(code []byte, decode func(string) ([]byte, error)) harness {
	return harness{filepath.Join("compiler", "own", helper), code, decode}
}

// Only syntax generated by the scalar reader can become a Blood string
// literal. In particular a probe cannot contain string interpolation.
var scalar = regexp.MustCompile(`^([a-z][A-Za-z0-9]*)\n((?:@overflow\(wrap\)\n)?fn ([a-z][A-Za-z0-9]*)\([a-z0-9: ,\[\]]+\) -> u64 \{ [A-Za-z0-9 +*/%<>&|^(){}\[\]-]+ \})$`)

const firstTest = `test "export checked graphs to Lean" {`

// The two compiler invocations use exactly the same definition text.
func scalarCases(records string) (string, error) {
	if !strings.HasSuffix(records, "\n") {
		return "", fmt.Errorf("missing probe boundary")
	}
	var cases strings.Builder
	for i, entry := range strings.Split(strings.TrimSuffix(records, "\n"), "\n\n") {
		probe := scalar.FindStringSubmatch(entry)
		if len(probe) != 4 || probe[1] != probe[3] {
			return "", fmt.Errorf("invalid scalar probe %d", i+1)
		}
		fmt.Fprintf(&cases, "        (%q, %q),\n", probe[1], probe[2])
	}
	return cases.String(), nil
}

func wireHarness(code []byte, records string) (harness, error) {
	const marker = "        // Insert scalar cases here.\n"
	if bytes.Count(code, []byte(marker)) != 1 {
		return harness{}, fmt.Errorf("expected one scalar case boundary")
	}
	cases, err := scalarCases(records)
	if err != nil {
		return harness{}, err
	}
	return ownership(bytes.Replace(code, []byte(marker), []byte(cases), 1), renderWire), nil
}

func batchHarness(code []byte, records string) (harness, error) {
	head, _, ok := strings.Cut(string(code), firstTest)
	if !ok {
		return harness{}, fmt.Errorf("missing test boundary")
	}
	cases, err := scalarCases(records)
	if err != nil {
		return harness{}, err
	}
	test := `test "export scalar batch" {
    let cases = [
` + cases + `    ]
    for (name, src) in cases {
        let body = lean_standalone(name, "namespace p;\n$src")?
        provide { std.sys.SystemStdio } { std.sys.Stdio.eprintln("LEAN $name $body") }
    }
}
`
	return ownership([]byte(head+test), batchRows), nil
}

// Emit only data. Arbitrary user function names need not be valid Lean
// identifiers and must never become declarations in the proof file.
func batchRows(transcript string) ([]byte, error) {
	var rows []string
	for line := range strings.Lines(transcript) {
		if !strings.HasPrefix(line, "LEAN ") {
			continue
		}
		name, term, err := parseRow(line)
		if err != nil {
			return nil, err
		}
		rows = append(rows, fmt.Sprintf("(%q, %s)", name, term))
	}
	if len(rows) == 0 {
		return nil, fmt.Errorf("empty graph transcript")
	}
	return []byte("[" + strings.Join(rows, ",\n ") + "]\n"), nil
}

func refillHarness(head, name string, decode func(string) ([]byte, error)) (harness, error) {
	cases, err := os.ReadFile(filepath.Join("bridge", "refill_cases.blood"))
	if err != nil {
		return harness{}, err
	}
	return probeHarness(head, name, decode, cases)
}

func probeHarness(head, name string, decode func(string) ([]byte, error), extras ...[]byte) (harness, error) {
	probes, err := os.ReadFile(filepath.Join("bridge", name+"_tests.blood"))
	if err != nil {
		return harness{}, err
	}
	parts := slices.Concat([][]byte{[]byte(head), probes}, extras)
	return ownership(bytes.Join(parts, []byte("\n")), decode), nil
}

// Both namespaces encode every type constructor with the same payload order.
func withTypes(name string) ([]byte, error) {
	code, err := os.ReadFile(filepath.Join("bridge", name))
	if err != nil {
		return nil, err
	}
	marker := []byte("// Insert type_rows.blood here.")
	if bytes.Count(code, marker) != 1 {
		return nil, fmt.Errorf("expected one type encoder boundary in %s", name)
	}
	types, err := os.ReadFile(filepath.Join("bridge", "type_rows.blood"))
	if err != nil {
		return nil, err
	}
	return bytes.Replace(code, marker, types, 1), nil
}

func prepare(args []string) (harness, error) {
	if slices.Equal(args, []string{"--bir"}) {
		code, err := os.ReadFile(filepath.Join("bridge", "bir_tests.blood"))
		if err != nil {
			return harness{}, err
		}
		records, err := os.ReadFile(filepath.Join("Tests", "Exports", "probes.txt"))
		if err != nil {
			return harness{}, err
		}
		return wireHarness(code, string(records))
	}
	if slices.Equal(args, []string{"--intern"}) {
		const name = "interner_tests.blood"
		code, err := withTypes(name)
		if err != nil {
			return harness{}, err
		}
		return harness{filepath.Join("compiler", "ir", name), code, renderIntern}, nil
	}
	if slices.Equal(args, []string{"--inference"}) {
		code, err := withTypes("inference_tests.blood")
		if err != nil {
			return harness{}, err
		}
		return harness{filepath.Join("compiler", "check", helper), code, renderInference}, nil
	}
	if slices.Equal(args, []string{"--stores"}) {
		return refillHarness("", "stores", renderStores)
	}
	code, err := withTypes(helper)
	if err != nil {
		return harness{}, err
	}
	switch len(args) {
	case 0:
		return ownership(code, render), nil
	case 1:
		switch args[0] {
		case "--paths":
			return ownership(code, renderPaths), nil
		case "--types":
			return ownership(code, renderTypes), nil
		case "--ownership", "--vacancies":
			head, _, ok := strings.Cut(string(code), firstTest)
			if !ok {
				return harness{}, fmt.Errorf("missing test boundary")
			}
			if args[0] == "--ownership" {
				return probeHarness(head, "ownership", renderOwnership)
			}
			return refillHarness(head, "vacancies", renderVacancies)
		}
		records, err := os.ReadFile(args[0])
		if err != nil {
			return harness{}, err
		}
		return batchHarness(code, string(records))
	default:
		return harness{}, fmt.Errorf("expected one probe file")
	}
}

func export(repo string, probes []string) ([]byte, error) {
	job, err := prepare(probes)
	if err != nil {
		return nil, err
	}
	dir, err := os.MkdirTemp("", "blood-export-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(dir)
	archive := filepath.Join(dir, "blood.tar")
	if _, err := run(repo, "git", "archive", "--output", archive, revision); err != nil {
		return nil, err
	}
	if _, err := run(dir, "tar", "-xf", archive); err != nil {
		return nil, err
	}
	if err := os.WriteFile(filepath.Join(dir, job.target), job.code, 0600); err != nil {
		return nil, err
	}
	transcript, err := run(dir, "blood", "test", job.target, "--show-output", "--no-color", "--engine", "native")
	if err != nil {
		return nil, err
	}
	return job.decode(transcript)
}

func main() {
	if len(os.Args) < 2 || len(os.Args) > 3 {
		fmt.Fprintln(os.Stderr, "usage: go run bridge/export.go /path/to/blood [--paths|--types|--ownership|--bir|--vacancies|--stores|--inference|--intern|probes.txt]")
		os.Exit(2)
	}
	data, err := export(os.Args[1], os.Args[2:])
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	if _, err := os.Stdout.Write(data); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
