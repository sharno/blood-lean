package probe

import (
	"bytes"
	"errors"
	"os"
	"path/filepath"
)

// Suite produces the scalar, linked cleanup and string ownership evidence
// in one batch. Each graph and wire pair uses the same source declaration.
func Suite() ([]byte, error) {
	const path = "Tests/Exports/probes.txt"
	code, err := withTypes(helper)
	if err != nil {
		return nil, err
	}
	records, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	graphs, err := batchHarness(code, string(records))
	if err != nil {
		return nil, err
	}
	binary, err := os.ReadFile(filepath.Join("bridge", "bir_tests.blood"))
	if err != nil {
		return nil, err
	}
	wire, err := wireHarness(binary, string(records))
	if err != nil {
		return nil, err
	}
	_, cases, found := bytes.Cut(wire.code, []byte("namespace blood.own;\n"))
	if !found {
		return nil, errors.New("missing BIR test namespace")
	}
	owners, err := os.ReadFile(filepath.Join("bridge", "ownership_tests.blood"))
	if err != nil {
		return nil, err
	}
	views, err := os.ReadFile(filepath.Join("bridge", "bir_views.blood"))
	if err != nil {
		return nil, err
	}
	return bytes.Join([][]byte{graphs.code, cases, owners, views}, []byte("\n")), nil
}

// Transcript requires all five observations from the same build.
// Lean checks lengths, ordering and internal names.
type Transcript struct {
	Graphs      []byte
	Modules     []byte
	Ownership   []byte
	ViewGraphs  []byte
	ViewModules []byte
}

func Project(raw string) (Transcript, error) {
	graphs, err := batchRows(raw)
	if err != nil {
		return Transcript{}, err
	}
	modules, err := renderWire(raw)
	if err != nil {
		return Transcript{}, err
	}
	ownership, err := namedRows(raw, "UNIFIED")
	if err != nil {
		return Transcript{}, err
	}
	viewGraphs, err := namedRows(raw, "VIEWGRAPH")
	if err != nil {
		return Transcript{}, err
	}
	viewModules, err := wireRows(raw, "VIEWBIR")
	if err != nil {
		return Transcript{}, err
	}
	return Transcript{Graphs: graphs, Modules: modules, Ownership: ownership,
		ViewGraphs: viewGraphs, ViewModules: viewModules}, nil
}
