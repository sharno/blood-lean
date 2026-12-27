package main

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

// A compiler is usable only once both its executable and its matching
// standard store have been built from the same archive.
type stagedSource struct {
	root     string
	database string
}

type compiler struct {
	source     stagedSource
	executable string
	standard   string
}

func (c compiler) env() []string {
	return []string{"BLOOD_STD_STORE=" + c.standard}
}

func invoke(dir string, env []string, name string, args ...string) ([]byte, error) {
	cmd := exec.Command(name, args...)
	cmd.Dir = dir
	cmd.Env = slices.Concat(os.Environ(), env)
	raw, err := cmd.CombinedOutput()
	if err != nil {
		return nil, fmt.Errorf("%s %s: %w\n%s", name, strings.Join(args, " "), err, raw)
	}
	return raw, nil
}

// Use the bootstrap closure declared at the revision, leaving unrelated
// apps and benchmarks out of the seed compiler's workspace.
var memberName = regexp.MustCompile(`^pkg/[a-zA-Z0-9_/-]+$`)

func members(manifest string) ([]string, error) {
	names := slices.Collect(func(yield func(string) bool) {
		for raw := range strings.Lines(manifest) {
			line := strings.TrimSpace(raw)
			if line != "" && !strings.HasPrefix(line, "#") && !yield(line) {
				return
			}
		}
	})
	if len(names) < 2 || names[0] != "std" || names[1] != "compiler" {
		return nil, errors.New("incomplete compiler workspace")
	}
	for i, name := range names[2:] {
		if !fs.ValidPath(name) || !memberName.MatchString(name) || slices.Contains(names[:i+2], name) {
			return nil, fmt.Errorf("unexpected bootstrap member %q", name)
		}
	}
	return names, nil
}

func (repo repository) stage(rev revision, work string) (stagedSource, error) {
	raw, err := repo.git(nil, "cat-file", "blob", string(rev)+":tools/bootstrap-members.txt")
	if err != nil {
		return stagedSource{}, err
	}
	paths, err := members(raw)
	if err != nil {
		return stagedSource{}, err
	}
	root := filepath.Join(work, "compiler")
	if err := os.Mkdir(root, 0700); err != nil {
		return stagedSource{}, err
	}
	archive := filepath.Join(work, "sources.tar")
	_, err = repo.git(nil, slices.Concat([]string{"archive", "--format=tar", "--output", archive, string(rev), "--", "package.blood"}, paths)...)
	if err != nil {
		return stagedSource{}, err
	}
	defer os.Remove(archive)
	if _, err := invoke(root, nil, "tar", "-xf", archive); err != nil {
		return stagedSource{}, err
	}
	manifest := "Workspace { members: [\"" + strings.Join(paths, "\", \"") + "\"] }\n"
	if err := os.WriteFile(filepath.Join(root, "workspace.blood"), []byte(manifest), 0600); err != nil {
		return stagedSource{}, err
	}
	return stagedSource{root, filepath.Join(work, "db")}, nil
}

func (s stagedSource) build(work, seed string) (compiler, error) {
	executable := filepath.Join(work, "blood-dev")
	standard := filepath.Join(work, "std-store")
	if _, err := invoke(s.root, []string{"BLOOD_STD_STORE=0"}, seed, "build", "--dev", "--db", s.database,
		"blood.drive.main", "-o", executable); err != nil {
		return compiler{}, err
	}
	if _, err := invoke(s.root, []string{"BLOOD_STD_STORE=0"}, executable, "build", "--db", s.database, "--std-store", standard); err != nil {
		return compiler{}, err
	}
	return compiler{s, executable, standard}, nil
}
