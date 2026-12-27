package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
)

type seriesReport struct {
	Revisions []revisionReport `json:"revisions"`
	ProofRuns int              `json:"proof_runs"`
}

type buildRevision func(revision, string) (nativeEvidence, error)
type verifyRevision func(string) (proofReport, error)

// The build and native probes run once for every commit, including
// reverts and changes outside the compiler. Only replay is shared.
func (refs inventory) checkSeries(commits []revision, rows []results, output func(revision) string,
	build buildRevision, verify verifyRevision) (seriesReport, error) {
	if err := refs.validateRows(commits, rows); err != nil {
		return seriesReport{}, err
	}
	seen := make(verifiedPrograms)
	reports := make([]revisionReport, len(commits))
	for i, rev := range commits {
		dir, err := filepath.Abs(output(rev))
		if err != nil {
			return seriesReport{}, err
		}
		if err := os.Mkdir(dir, 0700); err != nil {
			return seriesReport{}, err
		}
		native, err := build(rev, dir)
		if err != nil {
			return seriesReport{}, fmt.Errorf("native checks at %s: %w", rev, err)
		}
		checked, err := seen.certify(rev, dir, native.program, verify)
		if err != nil {
			return seriesReport{}, fmt.Errorf("proofs at %s: %w", rev, err)
		}
		reports[i] = revisionReport{rev, native.compiler, dir, checked, refs.describe(rows[i])}
	}
	return seriesReport{reports, len(seen)}, nil
}

func (b sourceBatch) runBatch(bootstrap string, output func(revision) string) (seriesReport, error) {
	tool, err := exec.LookPath(bootstrap)
	if err != nil {
		return seriesReport{}, err
	}
	seed, err := filepath.Abs(tool)
	if err != nil {
		return seriesReport{}, err
	}
	if err := subprocess(os.Stderr, nil, "lake", "build", "Tests"); err != nil {
		return seriesReport{}, err
	}
	build := func(rev revision, dir string) (nativeEvidence, error) {
		return b.repo.buildAndCheck(rev, seed, dir)
	}
	return b.refs.checkSeries(b.commits, b.rows, output, build, verifyEvidence)
}

func (b sourceBatch) certify(bootstrap, destination string) (revisionReport, error) {
	if len(b.commits) != 1 {
		return revisionReport{}, fmt.Errorf("expected one revision, got %d", len(b.commits))
	}
	result, err := b.runBatch(bootstrap, func(revision) string { return destination })
	if err != nil {
		return revisionReport{}, err
	}
	if len(result.Revisions) != 1 {
		return revisionReport{}, fmt.Errorf("expected one certificate, got %d", len(result.Revisions))
	}
	return result.Revisions[0], nil
}

func (repo repository) series(from, to, bootstrap, destination string) (seriesReport, error) {
	commits, err := repo.history(from, to)
	if err != nil {
		return seriesReport{}, err
	}
	batch, err := repo.scan(commits)
	if err != nil {
		return seriesReport{}, err
	}
	if err := os.Mkdir(destination, 0700); err != nil {
		return seriesReport{}, err
	}
	return batch.runBatch(bootstrap, func(rev revision) string {
		return filepath.Join(destination, string(rev))
	})
}
