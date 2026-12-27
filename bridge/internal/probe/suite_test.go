package probe

import (
	"bytes"
	"strings"
	"testing"
)

func TestSuite(t *testing.T) {
	t.Chdir("../../..")
	suite, err := Suite()
	if err != nil {
		t.Fatal(err)
	}
	for _, marker := range []string{
		"namespace blood.own;", `test "export scalar batch"`,
		`test "emit linked BIR to Lean"`, `test "export mixed ownership graphs to Lean"`,
		`test "emit ownership graphs and linked BIR"`, `priv fn lean_linked(`,
	} {
		if bytes.Count(suite, []byte(marker)) != 1 {
			t.Errorf("missing or repeated %s", marker)
		}
	}
	if bytes.Contains(suite, []byte("// Insert")) {
		t.Fatal("incomplete test assembly")
	}
}

func TestProject(t *testing.T) {
	const live = "UNIFIED finish ⟨14, [], ⟨1, [], []⟩⟩\n"
	const graph = "LEAN example ⟨[], []⟩\n"
	const bir = "BIR example 424952011e\n"
	const view = "VIEWGRAPH borrow ⟨[], []⟩\n"
	const wire = "VIEWBIR borrow 424952011f\n"
	const full = bir + live + graph + view + wire
	got, err := Project(full)
	if err != nil || string(got.Modules) != "example 424952011e\n" ||
		string(got.ViewGraphs) != "[(\"borrow\", ⟨[], []⟩)]\n" ||
		string(got.ViewModules) != "borrow 424952011f\n" ||
		string(got.Ownership) != "[(\"finish\", ⟨14, [], ⟨1, [], []⟩⟩)]\n" ||
		string(got.Graphs) != "[(\"example\", ⟨[], []⟩)]\n" {
		t.Fatalf("%s %s %s: %v", got.Modules, got.Graphs, got.Ownership, err)
	}
	for _, line := range []string{graph, live, bir, view, wire} {
		for _, replacement := range []string{"", strings.Fields(line)[0] + " bad .unsupported\n"} {
			partial := strings.Replace(full, line, replacement, 1)
			if _, err := Project(partial); err == nil {
				t.Errorf("accepted incomplete projection %q", partial)
			}
		}
	}
}
