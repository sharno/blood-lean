package probe

import (
	"bytes"
	"errors"
	"os"
	"path/filepath"
)

// Suite compiles all three probes in one test batch. The graph and wire
// inputs both come from the same list of declarations.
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
	return bytes.Join([][]byte{graphs.code, cases, owners}, []byte("\n")), nil
}

// Transcript contains three independent observations from the same build.
// Each must be present. Lean checks lengths, ordering and internal names.
type Transcript struct {
	Graphs    []byte
	Modules   []byte
	Ownership []byte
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
	return Transcript{graphs, modules, ownership}, nil
}
