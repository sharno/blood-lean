package main

import (
	"bytes"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestWorkspace(t *testing.T) {
	const manifest = "# Compiler closure\nstd\ncompiler\n\npkg/core\npkg/verify\n"
	got, err := members(manifest)
	if err != nil || !slices.Equal(got, []string{"std", "compiler", "pkg/core", "pkg/verify"}) {
		t.Fatalf("workspace %v, %v", got, err)
	}
	for _, bad := range []string{"", "std\n", "compiler\nstd\n", manifest + "pkg/core", manifest + "pkg/../apps", manifest + "pkg/bad path", manifest + "pkg/end\"]", manifest + "pkg//here", manifest + "--help"} {
		if _, err := members(bad); err == nil {
			t.Errorf("accepted manifest %q", bad)
		}
	}
}

func TestRevisionEvidence(t *testing.T) {
	const rev = revision("7360d62a84d75491b7709ec5ebbc60d05abd0123")
	obs := observations{Revision: rev, Ownership: "ownerTable", Graphs: "graphTable",
		Targets: "targetTable", ViewGraphs: "handleTable"}
	var b bytes.Buffer
	if err := obs.render(&b); err != nil {
		t.Fatal(err)
	}
	for _, key := range []string{string(rev), "ownerTable", "graphTable", "targetTable", "handleTable",
		"theorem ownership ", "theorem scalar ", "theorem basic ", "theorem views ",
		`include_str "Functions.ll"`, `include_str "Modules.hex"`, `include_str "Views.hex"`} {
		if strings.Count(b.String(), key) != 1 {
			t.Errorf("expected one %q", key)
		}
	}
}

func TestRevisionCoverage(t *testing.T) {
	original := sample(t).manifest
	modules := slices.Sorted(slices.Values(slices.Concat(original.Modules, []string{"Revision"})))
	extra := compiledRevision{t.TempDir()}.scope()
	names := []string{"Revision.basic", "Revision.ownership", "Revision.scalar", "Revision.views"}
	candidate := func(tests, proofs []string) audit {
		return audit{original.Declarations + len(names), modules, original.Axioms, original.Blood, tests, proofs}
	}
	ok := candidate(original.Tests, names)
	if _, err := extra.verify(ok, modules); err != nil {
		t.Fatal(err)
	}
	if _, err := (extraProofs{}).verify(ok, modules); err == nil {
		t.Error("accepted unexpected revision proofs")
	}
	for _, bad := range []audit{
		original,
		candidate(original.Tests, nil),
		candidate(original.Tests, names[1:]),
		candidate(original.Tests, names[:3]),
		candidate(original.Tests, slices.Concat(names, names)),
		candidate(slices.Concat(original.Tests, names[:1]), names[1:]),
		candidate(original.Tests, []string{names[1], names[0], names[2], names[3]}),
		candidate(original.Tests, []string{names[0], names[1], names[2], "Revision.unrelated"}),
	} {
		if _, err := extra.verify(bad, modules); err == nil {
			t.Errorf("accepted wrong revision evidence %#v", bad)
		}
	}
}

func TestProbeCannotOverwriteSource(t *testing.T) {
	t.Chdir("../..")
	d := t.TempDir()
	root := filepath.Join(d, "compiler", "own")
	if err := os.MkdirAll(root, 0700); err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(root, "lean_suite_tests.blood")
	const body = "previous source"
	if err := os.WriteFile(file, []byte(body), 0600); err != nil {
		t.Fatal(err)
	}
	c := compiler{stagedSource{d, filepath.Join(d, "db")}, filepath.Join(d, "blood-dev"), filepath.Join(d, "std-store")}
	if _, err := c.observe(); !os.IsExist(err) {
		t.Fatalf("expected existing file refusal: %v", err)
	}
	if got, err := os.ReadFile(file); err != nil || string(got) != body {
		t.Errorf("changed source %s, %v", got, err)
	}
}
