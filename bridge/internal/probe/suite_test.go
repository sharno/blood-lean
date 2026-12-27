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
	got, err := Project(bir + live + graph)
	if err != nil || string(got.Modules) != "example 424952011e\n" ||
		string(got.Ownership) != "[(\"finish\", ⟨14, [], ⟨1, [], []⟩⟩)]\n" ||
		string(got.Graphs) != "[(\"example\", ⟨[], []⟩)]\n" {
		t.Fatalf("%s %s %s: %v", got.Modules, got.Graphs, got.Ownership, err)
	}
	bad := strings.Replace(live, "[]", "[.unsupported]", 1)
	for _, partial := range []string{graph + live, graph + bir, live + bir, bad + bir + graph, bir + "BIR z f\n" + live + graph} {
		if _, err := Project(partial); err == nil {
			t.Errorf("accepted incomplete projection %q", partial)
		}
	}
}
