package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

type revisionReport struct {
	Commit        revision    `json:"revision"`
	Compiler      string      `json:"compiler"`
	Evidence      string      `json:"evidence"`
	Proofs        proofReport `json:"proofs"`
	PinnedSources differences `json:"pinned_source_differences"`
}

func (r compiledRevision) scope() extraProofs {
	return extraProofs{
		modules:  []string{"Revision"},
		env:      []string{"LEAN_PATH=" + r.dir},
		required: []string{"Revision.basic", "Revision.ownership", "Revision.scalar", "Revision.views"},
	}
}

func (c compiler) check(rev revision, dir string) (string, error) {
	version, err := invoke(c.source.root, c.env(), c.executable, "--version")
	if err != nil {
		return "", err
	}
	fmt.Fprintln(os.Stderr, "Comparing native values and traps")
	if err := c.compare(); err != nil {
		return "", err
	}
	fmt.Fprintln(os.Stderr, "Extracting scalar definitions from native LLVM output")
	ir, err := c.extract()
	if err != nil {
		return "", err
	}
	fmt.Fprintln(os.Stderr, "Collecting graphs, BIR and linked ownership declarations")
	transcript, err := c.observe()
	if err != nil {
		return "", err
	}
	if err := writeEvidence(dir, rev, transcript, ir); err != nil {
		return "", err
	}
	return strings.TrimSpace(string(version)), nil
}

// The caller supplies the seed. Only a newly created subdirectory holds
// build products. No checkout or global Blood installation is modified.
func (repo repository) buildAndCheck(rev revision, seed, dir string) (string, error) {
	work := filepath.Join(dir, "build")
	if err := os.Mkdir(work, 0700); err != nil {
		return "", err
	}
	defer os.RemoveAll(work)
	fmt.Fprintln(os.Stderr, "Building Blood", rev)
	source, err := repo.stage(rev, work)
	if err != nil {
		return "", err
	}
	c, err := source.build(work, seed)
	if err != nil {
		return "", err
	}
	return c.check(rev, dir)
}

func (repo repository) certify(ref, bootstrap, destination string) (revisionReport, error) {
	rev, err := repo.resolve(ref)
	if err != nil {
		return revisionReport{}, err
	}
	tool, err := exec.LookPath(bootstrap)
	if err != nil {
		return revisionReport{}, err
	}
	seed, err := filepath.Abs(tool)
	if err != nil {
		return revisionReport{}, err
	}
	refs, err := references()
	if err != nil {
		return revisionReport{}, err
	}
	rows, err := refs.inspect(repo, []revision{rev})
	if err != nil {
		return revisionReport{}, err
	}
	if len(rows) != 1 || len(rows[0]) != len(refs) {
		return revisionReport{}, fmt.Errorf("incomplete source inventory for %s", rev)
	}
	if err := subprocess(os.Stderr, nil, "lake", "build", "Tests"); err != nil {
		return revisionReport{}, err
	}
	dir, err := filepath.Abs(destination)
	if err != nil {
		return revisionReport{}, err
	}
	if err := os.Mkdir(dir, 0700); err != nil {
		return revisionReport{}, err
	}
	version, err := repo.buildAndCheck(rev, seed, dir)
	if err != nil {
		return revisionReport{}, err
	}
	fmt.Fprintln(os.Stderr, "Checking revision-specific evidence")
	proof, err := compileEvidence(dir)
	if err != nil {
		return revisionReport{}, err
	}
	verified, err := proof.scope().proofCheck()
	if err != nil {
		return revisionReport{}, err
	}
	return revisionReport{rev, version, dir, verified, refs.describe(rows[0])}, nil
}
