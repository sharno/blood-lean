package probe

import (
	"strings"
	"testing"
)

func TestRender(t *testing.T) {
	const data = "LEAN exampleA ⟨[.view 1], [.field 2], 0⟩\nLEAN exampleB ⟨[], [], 3⟩\n"
	got, err := render("runner header\n" + data + "ok\n")
	if err != nil {
		t.Fatal(err)
	}
	for _, part := range []string{Release, Revision, "def exampleA : Body", "⟨[.view 1], [.field 2], 0⟩", "[exampleA, exampleB]"} {
		if !strings.Contains(string(got), part) {
			t.Errorf("missing %q in\n%s", part, got)
		}
	}
}

func TestRenderWire(t *testing.T) {
	const transcript = "other output\nBIR a 424952011e00\nBIR b 00ff\n"
	got, err := renderWire(transcript)
	if err != nil || string(got) != "a 424952011e00\nb 00ff\n" {
		t.Fatalf("bad BIR bytes %q (%v)", got, err)
	}
	for _, bad := range []string{"", "BIR a A0", "BIR a 0", "BIR a zz", "BIR a 00 00", transcript + "BIR b "} {
		if got, err := renderWire(bad); err == nil || len(got) != 0 {
			t.Errorf("accepted malformed BIR transport %q", bad)
		}
	}
}

func TestRenderOwnership(t *testing.T) {
	const first = "UNIFIED finish ⟨14, [.int false 64], ⟨19, [], []⟩⟩"
	const second = "UNIFIED report ⟨14, [], ⟨20, [19], []⟩⟩"
	data, err := renderOwnership("LEAN ignore ⟨[], []⟩\n" + first + "\n" + second + "\n")
	if err != nil || strings.Contains(string(data), "ignore") ||
		!strings.Contains(string(data), "namespace Blood.Compiler.Ownership.Fixtures") ||
		!strings.Contains(string(data), "def finish : ResourceProc") ||
		!strings.Contains(string(data), "def program : List ResourceProc :=\n  [finish, report]") {
		t.Fatalf("unexpected linked program %q (%v)", data, err)
	}
	for _, bad := range []string{"LEAN ignore ⟨[], []⟩", "UNIFIED x ⟨.unsupported⟩", first + "\nUNIFIED report ⟨[]"} {
		if data, err := renderOwnership(bad); err == nil || len(data) != 0 {
			t.Errorf("accepted malformed ownership export %q", bad)
		}
	}
}

func TestRenderTypes(t *testing.T) {
	const matrix = "TYPES comparison ⟨[.infer 2], [.float 32], [], [⟨[], [], [(1, .kid 2 3 .collapse)]⟩]⟩"
	data, err := renderTypes("LEAN ignore ⟨[], []⟩\n" + matrix + "\n")
	if err != nil || strings.Contains(string(data), "ignore") ||
		!strings.Contains(string(data), "def comparison : Matrix") ||
		!strings.Contains(string(data), ".kid 2 3 .collapse") {
		t.Fatalf("unexpected matrix %q (%v)", data, err)
	}
	for _, bad := range []string{"ok\n", "TYPES a ⟨.unsupported⟩", matrix + "\nTYPES b ⟨[]"} {
		if data, err := renderTypes(bad); err == nil || len(data) != 0 {
			t.Fatalf("accepted bad matrix %q", bad)
		}
	}
}

func TestRenderVacancies(t *testing.T) {
	const graph = "VACANCY straight ⟨⟨[], [], [], [], [], [], []⟩, [], 0, [⟨.reached [], [], []⟩]⟩"
	const inputs = "NUMBERS straightInputs ⟨[], 0, [], [], [], [], [], []⟩"
	const record = graph + "\n" + inputs
	data, err := renderVacancies("PATH ignore ⟨[], []⟩\n" + record + "\n")
	if err != nil || strings.Contains(string(data), "ignore") ||
		!strings.Contains(string(data), "def straight : Snapshot") ||
		!strings.Contains(string(data), "def straightInputs : Numbers.Input") ||
		!strings.Contains(string(data), "def graphs : List Snapshot :=\n  [straight]") {
		t.Fatalf("unexpected snapshots %q (%v)", data, err)
	}
	for _, bad := range []string{
		"ok\n", graph, inputs, record + "\nVACANCY y ⟨[]",
		strings.Replace(record, "straightInputs", "otherInputs", 1),
		strings.Replace(record, ".reached", ".unsupported", 1),
	} {
		if data, err := renderVacancies(bad); err == nil || len(data) != 0 {
			t.Errorf("accepted bad graph %q", bad)
		}
	}
}

func TestRenderStores(t *testing.T) {
	const store = "STORES swap ⟨[⟨10, .intoEmpty, true⟩], [3], [0, 1], [⟨1, 2, ⟨0, [.index 5 1 .checked]⟩, 6, .plain⟩], .failed ⟨1, 2, .fillOccupied⟩⟩"
	data, err := renderStores("VACANCY ignore ⟨[]⟩\n" + store + "\n")
	if err != nil || strings.Contains(string(data), "ignore") ||
		!strings.Contains(string(data), "import Blood.Compiler.BIR.Stores.Model") ||
		!strings.Contains(string(data), "def swap : Snapshot") ||
		!strings.Contains(string(data), ".failed ⟨1, 2, .fillOccupied⟩") ||
		!strings.Contains(string(data), "def snapshots : List Snapshot :=\n  [swap]") {
		t.Fatalf("unexpected stores %q (%v)", data, err)
	}
	for _, bad := range []string{"ok\n", store + "\nSTORES x ⟨[]",
		strings.Replace(store, ".plain", ".unsupported", 1),
		strings.Replace(store, ".fillOccupied", ".unsupported", 1)} {
		if data, err := renderStores(bad); err == nil || len(data) != 0 {
			t.Errorf("accepted bad store %q", bad)
		}
	}
}

func TestRenderIntern(t *testing.T) {
	const first = "INTERN hit ⟨[0], 0, ⟨0⟩, [0], ⟨[], [], 0⟩⟩"
	const second = "INTERN miss ⟨[0], 1, ⟨1⟩, [0, 1], ⟨[31, 17], [some ⟨1⟩, some ⟨0⟩, none], 2⟩⟩"
	const hashes = "HASHES values ⟨[.infer 1], [17]⟩"
	input := hashes + "\n" + first + "\nOCCURS unrelated ⟨[]⟩\n" + second + "\n"
	got, err := renderIntern(input)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"import Blood.Compiler.Infer.Intern.Sample", "def hit : Sample",
		"def miss : Sample", "def values : HashVector", "[some ⟨1⟩, some ⟨0⟩, none]", "def calls : List Sample :=\n  [hit, miss]"} {
		if !strings.Contains(string(got), want) {
			t.Errorf("missing %q in %s", want, got)
		}
	}
	for _, bad := range []string{"ok", hashes, first, input + "INTERN broken ⟨", strings.Replace(input, "none", ".unsupported", 1)} {
		if data, err := renderIntern(bad); err == nil || len(data) != 0 {
			t.Errorf("accepted invalid interner snapshot %q", bad)
		}
	}
}

func TestRenderInference(t *testing.T) {
	const record = "UNION conflict ⟨⟨[], []⟩, ⟨3⟩, ⟨4⟩, some (.mismatch ⟨4⟩ ⟨5⟩), ⟨[], []⟩⟩"
	const search = "OCCURS search ⟨[.unit], ⟨[], []⟩, ⟨0⟩, ⟨0⟩, false, ⟨[], []⟩⟩"
	const bind = "BIND bindCycle ⟨[.unit], ⟨[], []⟩, ⟨0⟩, ⟨0⟩, some (.cycle ⟨1⟩ ⟨2⟩), ⟨[], []⟩⟩"
	const unify = "UNIFY viewHint ⟨[.unit], ⟨[], []⟩, ⟨0⟩, ⟨1⟩, .write, some (.viewMismatch ⟨0⟩ ⟨1⟩), ⟨[], []⟩⟩"
	const transcript = "STORES unrelated ⟨[]⟩\n" + record + "\n" + search + "\n" + bind + "\n" + unify + "\n"
	data, err := renderInference(transcript)
	if err != nil || strings.Contains(string(data), "unrelated") ||
		!strings.Contains(string(data), "import Blood.Compiler.Infer.Samples") ||
		!strings.Contains(string(data), "def search : Occurs.Sample") ||
		!strings.Contains(string(data), "def searches : List Occurs.Sample :=\n  [search]") ||
		!strings.Contains(string(data), "def bindings : List BindingSample :=\n  [bindCycle]") ||
		!strings.Contains(string(data), "def equations : List Unify.Sample :=\n  [viewHint]") ||
		!strings.Contains(string(data), "def conflict : Sample") ||
		!strings.Contains(string(data), "def unions : List Sample :=\n  [conflict]") {
		t.Fatalf("unexpected inference result %q (%v)", data, err)
	}
	for _, bad := range []string{"ok\n", transcript + "UNION x ⟨[]",
		strings.Replace(transcript, bind, "", 1),
		strings.Replace(transcript, unify, "", 1),
		strings.Replace(transcript, ".viewMismatch", ".unsupported", 1),
		strings.Replace(transcript, record, "", 1),
		strings.Replace(transcript, search, "", 1),
		strings.Replace(transcript, ".unit", ".unsupported", 1),
		strings.Replace(transcript, ".cycle", ".unsupported", 1),
		strings.Replace(transcript, ".mismatch", ".unsupported", 1)} {
		if data, err := renderInference(bad); err == nil || len(data) != 0 {
			t.Errorf("accepted bad inference record %q", bad)
		}
	}
}

func TestRejectIncompleteOutput(t *testing.T) {
	for _, transcript := range []string{
		"ok\n",
		"LEAN bad ⟨[]\n",
		"LEAN accepted ⟨[], 1⟩\nLEAN unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nLINK unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nREGION unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nCALLBACK unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nVIEWCALL unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nCLEAN unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nTASK unknown ⟨[.unsupported], 0⟩",
		"LEAN wrong ⟨[\"raw source\"], 1⟩\n",
	} {
		if data, err := render(transcript); err == nil || len(data) != 0 {
			t.Errorf("expected no generated declarations for %q", transcript)
		}
	}
}

func TestSeparateEnvironments(t *testing.T) {
	got, err := render("LEAN leaf ⟨[], 0⟩\nLINK outer ⟨4, [1], ⟨[], 0⟩⟩\n" +
		"REGION scratch ⟨[], 4⟩\nCALLBACK repeat ⟨⟨[], 4⟩, []⟩\n")
	if err != nil {
		t.Fatal(err)
	}
	for _, expected := range []string{"def outer : Decl", "List Body :=\n  [leaf]", "List Decl :=\n  [outer]",
		"List Body :=\n  [scratch]", "List Procedure :=\n  [repeat]"} {
		if !strings.Contains(string(got), expected) {
			t.Errorf("missing %q in\n%s", expected, got)
		}
	}
}

func TestWireHarness(t *testing.T) {
	const marker = "        // Insert scalar cases here.\n"
	const record = "inc\n@overflow(wrap)\nfn inc(x: u64) -> u64 { x + 1u64 }\n"
	job, err := wireHarness([]byte("header\n"+marker+"footer"), record)
	want := "header\n" + `        ("inc", "@overflow(wrap)\nfn inc(x: u64) -> u64 { x + 1u64 }"),` + "\nfooter"
	if err != nil || string(job.code) != want {
		t.Fatalf("unexpected linker harness %q (%v)", job.code, err)
	}
	for _, template := range []string{"", marker + marker} {
		if _, err := wireHarness([]byte(template), record); err == nil {
			t.Errorf("accepted ambiguous boundary %q", template)
		}
	}
	if _, err := wireHarness([]byte(marker), ""); err == nil {
		t.Error("accepted empty record")
	}
}

func TestScalarBatch(t *testing.T) {
	const template = "head\n" + `test "export checked graphs to Lean" { unreachable }`
	const records = "inc\n@overflow(wrap)\nfn inc(x: u64) -> u64 { x + 1u64 }\n\n" +
		"twice\nfn twice(xs: [u64], i: u64) -> u64 { xs[i] + xs[i] }\n"
	job, err := batchHarness([]byte(template), records)
	if err != nil {
		t.Fatal(err)
	}
	src := string(job.code)
	if !strings.HasPrefix(src, "head\n") || strings.Contains(src, "unreachable") ||
		!strings.Contains(src, `("inc", "@overflow(wrap)\nfn inc(x: u64) -> u64 { x + 1u64 }")`) ||
		!strings.Contains(src, `("twice", "fn twice(xs: [u64], i: u64) -> u64 { xs[i] + xs[i] }")`) {
		t.Fatalf("unexpected harness:\n%s", src)
	}
	data, err := job.decode("ok\nLEAN inc ⟨[], 1⟩\nLEAN twice ⟨[], 2⟩\n")
	if err != nil || string(data) != "[(\"inc\", ⟨[], 1⟩),\n (\"twice\", ⟨[], 2⟩)]\n" {
		t.Fatalf("unexpected graph data %q (%v)", data, err)
	}

	for _, bad := range []string{
		"", records + "\n", strings.TrimSuffix(records, "\n"),
		strings.ReplaceAll(records, "fn inc", "fn another"),
		strings.ReplaceAll(records, "x + 1u64", "$name"),
		strings.ReplaceAll(records, "x + 1u64", "\""),
	} {
		if _, err := batchHarness([]byte(template), bad); err == nil {
			t.Fatalf("accepted bad function record %q", bad)
		}
	}
	for _, bad := range []string{"", "LEAN inc ×\n", "LEAN inc ⟨.unsupported⟩\n", "LEAN bad ⟨[], #guard⟩"} {
		if _, err := job.decode(bad); err == nil {
			t.Fatalf("accepted bad graph %q", bad)
		}
	}
}

func TestPathTables(t *testing.T) {
	got, err := renderPaths("LEAN x ⟨[], 1⟩\nPATH x ⟨[], [], [], [], [], [], []⟩\n")
	if err != nil {
		t.Fatal(err)
	}
	if text := string(got); !strings.Contains(text, "def x : Export") ||
		!strings.Contains(text, "def tables : List Export :=\n  [x]") || strings.Contains(text, ": Body") {
		t.Fatalf("unexpected path table module:\n%s", text)
	}
	for _, bad := range []string{"LEAN x ⟨[], 1⟩\n", "PATH x ⟨.unsupported⟩\n", "PATH x ⟨[raw+]⟩\n"} {
		if data, err := renderPaths(bad); err == nil || len(data) != 0 {
			t.Fatalf("accepted bad table %q", bad)
		}
	}
}
