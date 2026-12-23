// Emit the exact internal definitions checked by Tests.LLVMText.
// Build from the repository root with go run bridge/ir/extract.go [blood].
package main

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

var header = regexp.MustCompile(`^define [^@]*@blood\$probe_probe\.([A-Za-z0-9_]+)\$`)
var exported = regexp.MustCompile(`(?m)^@export\("([a-z][A-Za-z0-9_]*)"\) pub fn ([a-z][A-Za-z0-9_]*)\(`)

func targets(source string) ([]string, error) {
	matches := exported.FindAllStringSubmatch(source, -1)
	if len(matches) == 0 || len(matches) != strings.Count(source, "@export(") {
		return nil, fmt.Errorf("expected named scalar exports")
	}
	names := make([]string, len(matches))
	for i, match := range matches {
		if match[1] != match[2] {
			return nil, fmt.Errorf("export alias %q for %q", match[1], match[2])
		}
		names[i] = match[1]
	}
	slices.Sort(names)
	if len(slices.Compact(names)) != len(names) {
		return nil, fmt.Errorf("duplicate scalar export")
	}
	return names, nil
}

func definitions(modules []string, names []string) (string, error) {
	selected := make(map[string]string, len(names))
	for _, module := range modules {
		lines := strings.SplitAfter(module, "\n")
		for i, line := range lines {
			match := header.FindStringSubmatch(line)
			if match == nil || !slices.Contains(names, match[1]) {
				continue
			}
			name := match[1]
			if _, exists := selected[name]; exists {
				return "", fmt.Errorf("ambiguous definition of %s", name)
			}
			end := slices.Index(lines[i:], "}\n")
			if end < 0 || slices.ContainsFunc(lines[i+1:i+end], func(s string) bool {
				return strings.HasPrefix(s, "define ")
			}) {
				return "", fmt.Errorf("incomplete definition of %s", name)
			}
			selected[name] = strings.Join(lines[i:i+end+1], "")
		}
	}
	var out strings.Builder
	for _, name := range names {
		body, ok := selected[name]
		if !ok {
			return "", fmt.Errorf("missing definition of %s", name)
		}
		out.WriteString(body)
	}
	return out.String(), nil
}

func extract(compiler, inputDir string) (string, error) {
	dir, err := os.MkdirTemp("", "blood-ir-")
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(dir)
	for _, name := range []string{"functions.blood", "package.blood"} {
		code, err := os.ReadFile(filepath.Join(inputDir, name))
		if err != nil {
			return "", err
		}
		if err := os.WriteFile(filepath.Join(dir, name), code, 0600); err != nil {
			return "", err
		}
	}
	code, err := os.ReadFile(filepath.Join(dir, "functions.blood"))
	if err != nil {
		return "", err
	}
	names, err := targets(string(code))
	if err != nil {
		return "", err
	}
	cmd := exec.Command(compiler, "build", "probe.main", "--emit", "ir", "-o", "output", "--no-color")
	cmd.Dir = dir
	if log, err := cmd.CombinedOutput(); err != nil {
		return "", fmt.Errorf("emit IR: %w\n%s", err, log)
	}
	paths, err := filepath.Glob(filepath.Join(dir, "output", "*.ll"))
	if err != nil {
		return "", err
	}
	var modules []string
	for _, file := range paths {
		data, err := os.ReadFile(file)
		if err != nil {
			return "", err
		}
		if bytes.Contains(data, []byte("@blood$probe_probe.")) {
			modules = append(modules, string(data))
		}
	}
	return definitions(modules, names)
}

func command(args []string) (string, error) {
	dir := filepath.Join("bridge", "ir", "input")
	switch len(args) {
	case 0:
		return extract("blood", dir)
	case 1:
		return extract(args[0], dir)
	case 2:
		return extract(args[0], args[1])
	default:
		return "", fmt.Errorf("usage: go run bridge/ir/extract.go [blood [input-directory]]")
	}
}

func main() {
	text, err := command(os.Args[1:])
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	if _, err := fmt.Print(text); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
