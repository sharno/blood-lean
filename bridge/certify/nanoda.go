package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
)

// JSON is nanoda's process interface. The two checks differ only by the
// allowlist. Neither one may accept a declaration on trust.
type checkerConfig struct {
	Export     string   `json:"export_file_path"`
	Workers    int      `json:"num_threads"`
	StackBytes int      `json:"stack_size_bytes"`
	Allowed    []string `json:"permitted_axioms"`
	Strict     bool     `json:"unpermitted_axiom_hard_error"`
	Nat        bool     `json:"nat_extension"`
	String     bool     `json:"string_extension"`
	Names      []string `json:"pp_declars"`
	Print      bool     `json:"pp_to_stdout"`
	Success    bool     `json:"print_success_message"`
}

func (r verifiedRoots) config(dir string, allowed []string) checkerConfig {
	return checkerConfig{
		Export:  filepath.Join(dir, "proofs.ndjson"),
		Workers: 4, StackBytes: 512 << 20, Allowed: allowed,
		Strict: true, Nat: true, String: true, Names: r.names, Print: true, Success: true,
	}
}

func (c checkerConfig) check(dir string) ([]byte, error) {
	file := filepath.Join(dir, "nanoda.json")
	data, err := json.Marshal(c)
	if err != nil {
		return nil, err
	}
	if err := os.WriteFile(file, data, 0600); err != nil {
		return nil, err
	}
	// Select the independent kernel distributed with the project toolchain.
	return exec.Command("lake", "env", "nanoda_bin", file).Output()
}

// Request each theorem by name. A successful check of an empty or
// incomplete export must not count as a check of the requested roots.
func (r verifiedRoots) receipt(raw string) (int, error) {
	remaining := r.names
	for line := range strings.Lines(raw) {
		payload, theorem := strings.CutPrefix(line, "theorem ")
		if !theorem {
			continue
		}
		n, _, ok := strings.Cut(payload, " ")
		name, _, _ := strings.Cut(n, ".{")
		if !ok || len(remaining) == 0 || name != remaining[0] {
			return 0, fmt.Errorf("unexpected theorem in independent check: %q", name)
		}
		remaining = remaining[1:]
	}
	if len(remaining) != 0 {
		return 0, fmt.Errorf("unconfirmed theorem %s", remaining[0])
	}
	_, last, _ := strings.Cut(strings.TrimSuffix(raw, "\n"), "\nChecked ")
	count, tail, found := strings.Cut(last, " ")
	n, err := strconv.Atoi(count)
	if !found || tail != "declarations with no errors" || err != nil || n < len(r.names) {
		return 0, errors.New("invalid independent kernel summary")
	}
	return n, nil
}

func (r verifiedRoots) recheck(dir string) (int, error) {
	_, negative := r.config(dir, []string{"propext", "Quot.sound"}).check(dir)
	var failure *exec.ExitError
	if !errors.As(negative, &failure) || !bytes.Contains(failure.Stderr, []byte(`unpermitted axiom "Classical.choice"`)) {
		return 0, fmt.Errorf("independent kernel did not reject the missing axiom as expected (%v)", negative)
	}
	result, err := r.config(dir, r.manifest.Axioms).check(dir)
	if err != nil {
		var exit *exec.ExitError
		if errors.As(err, &exit) {
			return 0, fmt.Errorf("independent kernel: %w\n%s", err, exit.Stderr)
		}
		return 0, err
	}
	return r.receipt(string(result))
}
