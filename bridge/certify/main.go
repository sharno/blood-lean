// Command certify rechecks the project from the repository root.
// A completed comparison writes one JSON record, including mismatches.
package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"slices"
	"strings"
)

// subprocess separates machine-readable output from progress and diagnostic text.
func subprocess(stdout io.Writer, env []string, name string, args ...string) error {
	cmd := exec.Command(name, args...)
	cmd.Stdout = stdout
	cmd.Stderr = os.Stderr
	cmd.Env = slices.Concat(os.Environ(), env)
	if err := cmd.Run(); err != nil {
		return fmt.Errorf("%s %s: %w", name, strings.Join(args, " "), err)
	}
	return nil
}

func decode[T any](raw []byte) (T, error) {
	var result T
	if !json.Valid(raw) {
		return result, errors.New("expected exactly one JSON value")
	}
	parser := json.NewDecoder(bytes.NewReader(raw))
	parser.DisallowUnknownFields()
	err := parser.Decode(&result)
	return result, err
}

func references() (inventory, error) {
	return parseInventory(os.DirFS("bridge/upstream"), selections)
}

var errSourceMismatch = errors.New("source selections differ from pinned locations")

func compareRevisions(report *json.Encoder, repo repository, commits []revision) error {
	refs, err := references()
	if err != nil {
		return err
	}
	rows, err := refs.inspect(repo, commits)
	if err != nil {
		return err
	}
	result, err := refs.report(commits, rows)
	if err != nil {
		return err
	}
	if err := report.Encode(result); err != nil {
		return err
	}
	if result.Exact != result.Revisions {
		return errSourceMismatch
	}
	return nil
}

func run(args []string, out io.Writer) error {
	report := json.NewEncoder(out)
	switch {
	case slices.Equal(args, []string{"proofs"}):
		checked, err := (extraProofs{}).proofCheck()
		if err != nil {
			return err
		}
		return report.Encode(checked)
	case len(args) == 5 && args[0] == "revision":
		result, err := repository(args[1]).certify(args[2], args[3], args[4])
		if err != nil {
			return err
		}
		return report.Encode(result)
	case len(args) == 6 && args[0] == "series":
		result, err := repository(args[1]).series(args[2], args[3], args[4], args[5])
		if err != nil {
			return err
		}
		return report.Encode(result)
	case len(args) == 2 && args[0] == "archive":
		refs, err := references()
		if err != nil {
			return err
		}
		rs, err := refs.archive(os.DirFS(args[1]))
		if err != nil {
			return err
		}
		if err := report.Encode(refs.describe(rs)); err != nil {
			return err
		}
		if slices.ContainsFunc(rs, func(s correspondence) bool { return s != identical }) {
			return errSourceMismatch
		}
		return nil
	case len(args) == 3 && args[0] == "sources":
		repo := repository(args[1])
		commit, err := repo.resolve(args[2])
		if err != nil {
			return err
		}
		return compareRevisions(report, repo, []revision{commit})
	case len(args) == 4 && args[0] == "range":
		repo := repository(args[1])
		commits, err := repo.history(args[2], args[3])
		if err != nil {
			return err
		}
		return compareRevisions(report, repo, commits)
	default:
		return errors.New("usage: go run ./bridge/certify (proofs | archive DIR | sources REPO REV | range REPO FROM TO | revision REPO REV SEED NEW-DIR | series REPO FROM TO SEED NEW-DIR)")
	}
}

func main() {
	if err := run(os.Args[1:], os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
