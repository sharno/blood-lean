package main

import (
	"bytes"
	"errors"
	"fmt"
	"io/fs"
	"iter"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// The declaration count includes definitions and generated helpers. The two
// theorem lists include every private name and every generated theorem too.
type audit struct {
	Declarations int      `json:"declarations"`
	Modules      []string `json:"modules"`
	Axioms       []string `json:"axioms"`
	Blood        []string `json:"blood"`
	Tests        []string `json:"tests"`
}

type verifiedRoots struct {
	names    []string
	manifest audit
}

func strictOrder(names []string) bool {
	return len(names) > 0 && names[0] != "" && slices.IsSorted(names) &&
		len(slices.Compact(slices.Clone(names))) == len(names)
}

// A stale object file can appear in leanchecker's directory walk. An orphaned
// source can be missing from both the import graph and kernel replay.
func matchingModules(actual, expected []string) error {
	if !strictOrder(expected) {
		return errors.New("missing or duplicated source modules")
	}
	if slices.Equal(actual, expected) {
		return nil
	}
	for _, name := range expected {
		if _, found := slices.BinarySearch(actual, name); !found {
			return fmt.Errorf("missing module %s", name)
		}
	}
	for _, name := range actual {
		if _, found := slices.BinarySearch(expected, name); !found {
			return fmt.Errorf("unexpected module %s, check for stale build files", name)
		}
	}
	return errors.New("duplicated or unordered modules")
}

func (a audit) verify(sources []string) (verifiedRoots, error) {
	if err := matchingModules(a.Modules, sources); err != nil {
		return verifiedRoots{}, fmt.Errorf("import coverage: %w", err)
	}
	if !slices.Equal(a.Axioms, []string{"Classical.choice", "Quot.sound", "propext"}) {
		return verifiedRoots{}, fmt.Errorf("unexpected axiom set: %v", a.Axioms)
	}
	names := slices.Sorted(slices.Values(slices.Concat(a.Blood, a.Tests)))
	if !strictOrder(a.Blood) || !strictOrder(a.Tests) || !strictOrder(names) || a.Declarations < len(names) {
		return verifiedRoots{}, errors.New("inconsistent theorem selection")
	}
	return verifiedRoots{names, a}, nil
}

// Only the two project libraries are roots. The driver is outside them,
// so it cannot become part of the evidence it audits.
func visitModules(files fs.FS, visit func(string) bool) error {
	for _, root := range []string{"Blood", "Tests"} {
		if _, err := fs.Stat(files, root+".lean"); err != nil {
			return err
		}
		if !visit(root) {
			return nil
		}
		err := fs.WalkDir(files, root, func(path string, d fs.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if !d.IsDir() && strings.HasSuffix(path, ".lean") {
				module := strings.ReplaceAll(strings.TrimSuffix(path, ".lean"), "/", ".")
				if !visit(module) {
					return errStopWalk
				}
			}
			return nil
		})
		if errors.Is(err, errStopWalk) {
			return nil
		}
		if err != nil {
			return err
		}
	}
	return nil
}

var errStopWalk = errors.New("source inventory stopped")

func sourceNames(files fs.FS) ([]string, error) {
	var scanErr error
	modules := slices.Sorted(func(yield func(string) bool) { scanErr = visitModules(files, yield) })
	if scanErr != nil {
		return nil, scanErr
	}
	return modules, nil
}

func replayNames(raw string) iter.Seq[string] {
	return func(yield func(string) bool) {
		for line := range strings.Lines(raw) {
			name, replayed := strings.CutPrefix(strings.TrimSuffix(line, "\n"), "replaying ")
			if replayed && !yield(name) {
				return
			}
		}
	}
}

type proofReport struct {
	Modules            int      `json:"modules"`
	Declarations       int      `json:"declarations"`
	Axioms             []string `json:"axioms"`
	LibraryTheorems    int      `json:"library_theorems"`
	TestTheorems       int      `json:"test_theorems"`
	IndependentClosure int      `json:"independently_checked_with_dependencies"`
}

func auditProject(dir string, sources []string) (verifiedRoots, error) {
	var raw bytes.Buffer
	file := filepath.Join(dir, "proofs.ndjson")
	if err := subprocess(&raw, []string{"BLOOD_LEAN_EXPORT=" + file}, "lake", "env", "lean", "-DwarningAsError=true", "bridge/certify/Audit.lean"); err != nil {
		return verifiedRoots{}, fmt.Errorf("axiom audit: %w\n%s", err, raw.String())
	}
	a, err := decode[audit](raw.Bytes())
	if err != nil {
		return verifiedRoots{}, fmt.Errorf("audit manifest: %w", err)
	}
	return a.verify(sources)
}

func proofCheck() (proofReport, error) {
	sources, err := sourceNames(os.DirFS("."))
	if err != nil {
		return proofReport{}, err
	}
	for _, args := range [][]string{{"build"}, {"test"}, {"lint", "Blood", "Tests"}} {
		if err := subprocess(os.Stderr, nil, "lake", args...); err != nil {
			return proofReport{}, err
		}
	}
	fmt.Fprintln(os.Stderr, "Replaying Lean modules")
	replay, err := output("lake", "env", "leanchecker", "--verbose", "Blood", "Tests")
	if err != nil {
		return proofReport{}, fmt.Errorf("kernel replay: %w\n%s", err, replay)
	}
	if err := matchingModules(slices.Sorted(replayNames(string(replay))), sources); err != nil {
		return proofReport{}, fmt.Errorf("kernel coverage: %w", err)
	}
	dir, err := os.MkdirTemp("", "blood-lean-audit-")
	if err != nil {
		return proofReport{}, err
	}
	defer os.RemoveAll(dir)
	fmt.Fprintln(os.Stderr, "Auditing axiom dependencies and exporting theorems")
	roots, err := auditProject(dir, sources)
	if err != nil {
		return proofReport{}, err
	}
	fmt.Fprintf(os.Stderr, "Rechecking %d theorems with nanoda\n", len(roots.names))
	checked, err := roots.recheck(dir)
	if err != nil {
		return proofReport{}, err
	}
	a := roots.manifest
	return proofReport{len(sources), a.Declarations, a.Axioms, len(a.Blood), len(a.Tests), checked}, nil
}
