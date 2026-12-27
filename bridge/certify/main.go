// Command certify rechecks the project from the repository root.
// A successful command writes one JSON record, suitable for a build log.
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

func output(name string, args ...string) ([]byte, error) {
	var b bytes.Buffer
	if err := subprocess(&b, nil, name, args...); err != nil {
		return nil, err
	}
	return b.Bytes(), nil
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

func run(args []string, out io.Writer) error {
	report := json.NewEncoder(out)
	switch {
	case slices.Equal(args, []string{"proofs"}):
		checked, err := proofCheck()
		if err != nil {
			return err
		}
		return report.Encode(checked)
	default:
		return errors.New("usage: go run ./bridge/certify proofs")
	}
}

func main() {
	if err := run(os.Args[1:], os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
