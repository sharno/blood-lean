package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

type revisionReport struct {
	Commit   revision `json:"revision"`
	Compiler string   `json:"compiler"`
	Evidence string   `json:"evidence"`
	verifiedEvidence
	PinnedSources differences `json:"pinned_source_differences"`
}

func (r compiledRevision) scope() extraProofs {
	return extraProofs{
		modules:  []string{"Revision"},
		env:      []string{"LEAN_PATH=" + r.dir},
		required: []string{"Revision.basic", "Revision.ownership", "Revision.scalar", "Revision.views"},
	}
}

type nativeEvidence struct {
	compiler string
	program  proofInputs
}

func (c compiler) check() (nativeEvidence, error) {
	version, err := invoke(c.source.root, c.env(), c.executable, "--version")
	if err != nil {
		return nativeEvidence{}, err
	}
	fmt.Fprintln(os.Stderr, "Comparing native values and traps")
	if err := c.compare(); err != nil {
		return nativeEvidence{}, err
	}
	fmt.Fprintln(os.Stderr, "Extracting scalar definitions from native LLVM output")
	ir, err := c.extract()
	if err != nil {
		return nativeEvidence{}, err
	}
	fmt.Fprintln(os.Stderr, "Collecting graphs, BIR and linked ownership declarations")
	transcript, err := c.observe()
	if err != nil {
		return nativeEvidence{}, err
	}
	program, err := inputs(transcript, ir)
	if err != nil {
		return nativeEvidence{}, err
	}
	return nativeEvidence{strings.TrimSpace(string(version)), program}, nil
}

// The caller supplies the seed. Only a newly created subdirectory holds
// build products. No checkout or global Blood installation is modified.
func (repo repository) buildAndCheck(rev revision, seed, dir string) (nativeEvidence, error) {
	work := filepath.Join(dir, "build")
	if err := os.Mkdir(work, 0700); err != nil {
		return nativeEvidence{}, err
	}
	defer os.RemoveAll(work)
	fmt.Fprintln(os.Stderr, "Building Blood", rev)
	source, err := repo.stage(rev, work)
	if err != nil {
		return nativeEvidence{}, err
	}
	c, err := source.build(work, seed)
	if err != nil {
		return nativeEvidence{}, err
	}
	return c.check()
}

func verifyEvidence(dir string) (proofReport, error) {
	fmt.Fprintln(os.Stderr, "Checking revision-specific evidence")
	proof, err := compileEvidence(dir)
	if err != nil {
		return proofReport{}, err
	}
	return proof.scope().proofCheck()
}

type verifiedEvidence struct {
	ProofRevision revision    `json:"proof_revision"`
	Proofs        proofReport `json:"proofs"`
}

// Only verified results from this invocation can be reused. In particular,
// a failed kernel check cannot populate the table for another revision.
type verifiedPrograms map[proofInputs]verifiedEvidence

func (seen verifiedPrograms) certify(rev revision, dir string, p proofInputs, verify verifyRevision) (verifiedEvidence, error) {
	if err := p.save(dir, rev); err != nil {
		return verifiedEvidence{}, err
	}
	if checked, ok := seen[p]; ok {
		fmt.Fprintln(os.Stderr, "Identical proof inputs to", checked.ProofRevision)
		return checked, nil
	}
	proof, err := verify(dir)
	if err != nil {
		return verifiedEvidence{}, err
	}
	checked := verifiedEvidence{rev, proof}
	seen[p] = checked
	return checked, nil
}
