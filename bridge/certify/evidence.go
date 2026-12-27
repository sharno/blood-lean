package main

import (
	"bytes"
	_ "embed"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"text/template"

	"github.com/sharno/blood-lean/bridge/internal/probe"
)

//go:embed Revision.lean.tmpl
var revisionTemplate string

type observations struct {
	Ownership  string
	Graphs     string
	Targets    string
	ViewGraphs string
}

func (o observations) render(out io.Writer) error {
	code, err := template.New("Revision.lean").Option("missingkey=error").Parse(revisionTemplate)
	if err != nil {
		return err
	}
	return code.Execute(out, o)
}

// This is the entire input to one replay. Keep provenance separate so
// equality compares every byte of the Lean module and its three imports.
type proofInputs struct {
	scalars, views, functions, module string
}

// The IR decoder is an untrusted producer of terms. The proof checks
// that printing those terms reproduces the original LLVM definitions.
func inputs(rows probe.Transcript, ir []byte) (proofInputs, error) {
	decode := exec.Command("go", "run", "bridge/ir/decode/main.go", "--batch")
	decode.Stdin = bytes.NewReader(ir)
	decode.Stderr = os.Stderr
	terms, err := decode.Output()
	if err != nil {
		return proofInputs{}, fmt.Errorf("decoding LLVM: %w", err)
	}
	o := observations{Ownership: string(rows.Ownership),
		Graphs: string(rows.Graphs), Targets: string(terms), ViewGraphs: string(rows.ViewGraphs)}
	var code bytes.Buffer
	if err := o.render(&code); err != nil {
		return proofInputs{}, err
	}
	return proofInputs{string(rows.Modules), string(rows.ViewModules), string(ir), code.String()}, nil
}

func (p proofInputs) save(dir string, rev revision) error {
	for _, file := range []struct {
		name string
		data string
	}{
		{"Modules.hex", p.scalars}, {"Views.hex", p.views},
		{"Functions.ll", p.functions}, {"Revision.lean", p.module},
		{"source-revision", string(rev) + "\n"},
	} {
		if err := os.WriteFile(filepath.Join(dir, file.name), []byte(file.data), 0600); err != nil {
			return err
		}
	}
	return nil
}

func (c compiler) observe() (probe.Transcript, error) {
	code, err := probe.Suite()
	if err != nil {
		return probe.Transcript{}, err
	}
	const script = "compiler/own/lean_suite_tests.blood"
	f, err := os.OpenFile(filepath.Join(c.source.root, script), os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	if err != nil {
		return probe.Transcript{}, err
	}
	if _, err := f.Write(code); err != nil {
		f.Close()
		return probe.Transcript{}, err
	}
	if err := f.Close(); err != nil {
		return probe.Transcript{}, err
	}
	transcript, err := invoke(c.source.root, c.env(), c.executable, "test", "--db", c.source.database, script, "--show-output", "--no-color", "--engine", "native")
	if err != nil {
		return probe.Transcript{}, err
	}
	return probe.Project(string(transcript))
}

func (c compiler) extract() ([]byte, error) {
	var buf bytes.Buffer
	if err := subprocess(&buf, c.env(), "go", "run", "bridge/ir/extract.go", c.executable, "Tests/Exports"); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

func (c compiler) compare() error {
	// Keep the system C toolchain on PATH, especially on Darwin.
	lib, err := filepath.Abs(".lake/build/lib/lean")
	if err != nil {
		return err
	}
	return subprocess(os.Stderr, slices.Concat(c.env(), []string{"LEAN_PATH=" + lib}), "lean", "--run", "bridge/Compare.lean", c.executable)
}

type compiledRevision struct {
	dir string
}

func compileEvidence(dir string) (compiledRevision, error) {
	if err := subprocess(os.Stderr, nil, "lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "-Dlinter.all=true",
		"--root="+dir, "-o", filepath.Join(dir, "Revision.olean"), filepath.Join(dir, "Revision.lean")); err != nil {
		return compiledRevision{}, err
	}
	return compiledRevision{dir}, nil
}
