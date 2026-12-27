package main

import (
	"bytes"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"os/exec"
	"slices"
	"strings"
)

type repository string
type revision string
type blob string

func (repo repository) git(input io.Reader, args ...string) (string, error) {
	cmd := exec.Command("git", slices.Concat([]string{"--no-replace-objects", "-C", string(repo)}, args)...)
	cmd.Stdin = input
	out, err := cmd.Output()
	if err != nil {
		var exit *exec.ExitError
		if errors.As(err, &exit) {
			return "", fmt.Errorf("git %s: %w\n%s", strings.Join(args, " "), err, exit.Stderr)
		}
		return "", err
	}
	return string(out), nil
}

func objectName(name string) bool {
	_, err := hex.DecodeString(name)
	return (len(name) == 40 || len(name) == 64) && err == nil
}

func (repo repository) resolve(ref string) (revision, error) {
	out, err := repo.git(nil, "rev-parse", "--verify", "--end-of-options", ref+"^{commit}")
	if err != nil {
		return "", err
	}
	name := strings.TrimSuffix(out, "\n")
	if !objectName(name) {
		return "", fmt.Errorf("invalid commit %q", name)
	}
	return revision(name), nil
}

// A side branch that happens to be an ancestor is not a valid lower
// bound. Check each parent link, including the very first one.
func chain(start, end revision, log string) ([]revision, error) {
	lines := slices.Collect(strings.Lines(log))
	commits := make([]revision, len(lines)+1)
	commits[0] = start
	for i, line := range lines {
		fields := strings.Fields(line)
		if len(fields) < 2 || !objectName(fields[0]) || fields[1] != string(commits[i]) {
			return nil, fmt.Errorf("broken first-parent history after %s", commits[i])
		}
		commits[i+1] = revision(fields[0])
	}
	if commits[len(lines)] != end {
		return nil, errors.New("range does not reach the requested revision")
	}
	return commits, nil
}

func (repo repository) history(from, to string) ([]revision, error) {
	start, err := repo.resolve(from)
	if err != nil {
		return nil, err
	}
	end, err := repo.resolve(to)
	if err != nil {
		return nil, err
	}
	raw, err := repo.git(nil, "rev-list", "--first-parent", "--parents", "--reverse", string(start)+".."+string(end))
	if err != nil {
		return nil, err
	}
	return chain(start, end, raw)
}

type sourceVersion interface {
	load(repository) (comparisonInput, error)
}

type comparisonInput func(comparison) correspondence

type absent struct{}

func (absent) load(repository) (comparisonInput, error) {
	return func(comparison) correspondence { return missing }, nil
}

func (id blob) load(repo repository) (comparisonInput, error) {
	content, err := repo.git(nil, "cat-file", "blob", string(id))
	if err != nil {
		return nil, err
	}
	return func(check comparison) correspondence { return check(content) }, nil
}

func parseVersion(query, response string) (sourceVersion, error) {
	if response == query+" missing" {
		return absent{}, nil
	}
	fields := strings.Fields(response)
	if len(fields) != 3 || !objectName(fields[0]) || fields[1] != "blob" ||
		(fields[2] != "100644" && fields[2] != "100755") {
		return nil, fmt.Errorf("unexpected source object for %s: %q", query, response)
	}
	return blob(fields[0]), nil
}

// Ask Git about every (revision, path) pair. Reuse comparisons only for
// the same content object, including when a later commit reverts a change.
func (repo repository) versions(commits []revision, file sourceFile) ([]sourceVersion, error) {
	query := func(c revision) string { return string(c) + ":" + string(file) }
	var stdin bytes.Buffer
	for _, c := range commits {
		fmt.Fprintln(&stdin, query(c))
	}
	raw, err := repo.git(&stdin, "cat-file", "--batch-check=%(objectname) %(objecttype) %(objectmode)")
	if err != nil {
		return nil, err
	}
	lines := slices.Collect(strings.Lines(raw))
	if len(lines) != len(commits) {
		return nil, fmt.Errorf("incomplete history for %s", file)
	}
	versions := make([]sourceVersion, len(lines))
	for i, line := range lines {
		parsed, err := parseVersion(query(commits[i]), strings.TrimSuffix(line, "\n"))
		if err != nil {
			return nil, err
		}
		versions[i] = parsed
	}
	return versions, nil
}

func (refs inventory) inspect(repo repository, commits []revision) ([]results, error) {
	rows := make([]results, len(commits))
	for i := range rows {
		rows[i] = make(results, len(refs))
	}
	for _, file := range refs.files() {
		versions, err := repo.versions(commits, file)
		if err != nil {
			return nil, err
		}
		// One row per commit, one column per selection. A given path
		// can supply many disjoint pieces of compiler code.
		seen := make(map[sourceVersion]int)
		for i, v := range versions {
			first, found := seen[v]
			if found {
				for j, ref := range refs {
					if ref.file == file {
						rows[i][j] = rows[first][j]
					}
				}
				continue
			}
			read, err := v.load(repo)
			if err != nil {
				return nil, err
			}
			for j, ref := range refs {
				if ref.file == file {
					rows[i][j] = read(ref.check)
				}
			}
			seen[v] = i
		}
	}
	return rows, nil
}

// Each report and build uses the same resolved commits and source observations.
type sourceBatch struct {
	repo    repository
	refs    inventory
	commits []revision
	rows    []results
}

func (refs inventory) scan(repo repository, commits []revision) (sourceBatch, error) {
	rows, err := refs.inspect(repo, commits)
	if err != nil {
		return sourceBatch{}, err
	}
	return sourceBatch{repo, refs, commits, rows}, nil
}

func (b sourceBatch) report() (rangeReport, error) {
	return b.refs.report(b.commits, b.rows)
}

type releaseTag string

// Resolve the tag once. Only the immutable commit goes into the build.
func (refs inventory) release(repo repository, tag releaseTag, pin revision) (sourceBatch, error) {
	rev, err := repo.resolve("refs/tags/" + string(tag))
	if err != nil {
		return sourceBatch{}, err
	}
	if rev != pin {
		return sourceBatch{}, fmt.Errorf("Blood %s points to %s, expected %s", tag, rev, pin)
	}
	batch, err := refs.scan(repo, []revision{rev})
	if err != nil {
		return sourceBatch{}, err
	}
	result, err := batch.report()
	if err != nil {
		return sourceBatch{}, err
	}
	if result.Exact != 1 {
		return sourceBatch{}, fmt.Errorf("%w for Blood %s, run certify sources for details", errSourceMismatch, tag)
	}
	return batch, nil
}

type transition struct {
	Revision revision `json:"revision"`
	differences
}

type rangeReport struct {
	From        revision     `json:"from"`
	Through     revision     `json:"through"`
	Revisions   int          `json:"revisions"`
	Files       int          `json:"source_files"`
	Selections  int          `json:"selections"`
	Exact       int          `json:"exact_revisions"`
	Transitions []transition `json:"transitions"`
}

func (refs inventory) validateRows(commits []revision, rows []results) error {
	if len(commits) == 0 || len(rows) != len(commits) {
		return errors.New("incomplete scan")
	}
	for _, row := range rows {
		if len(refs) == 0 || len(row) != len(refs) {
			return errors.New("incomplete comparison")
		}
		if slices.ContainsFunc(row, func(s correspondence) bool { return s < identical || s > missing }) {
			return errors.New("unobserved source")
		}
	}
	return nil
}

func (refs inventory) report(commits []revision, rows []results) (rangeReport, error) {
	if err := refs.validateRows(commits, rows); err != nil {
		return rangeReport{}, err
	}
	exact := 0
	for _, row := range rows {
		if !slices.ContainsFunc(row, func(s correspondence) bool { return s != identical }) {
			exact++
		}
	}
	changes := slices.Collect(func(yield func(transition) bool) {
		for i, row := range rows {
			if i == 0 || !slices.Equal(row, rows[i-1]) {
				if !yield(transition{commits[i], refs.describe(row)}) {
					return
				}
			}
		}
	})
	return rangeReport{commits[0], commits[len(commits)-1], len(commits), len(refs.files()), len(refs), exact, changes}, nil
}
