package main

import (
	"strings"
	"testing"
)

func TestRender(t *testing.T) {
	const data = "LEAN exampleA ⟨[.view 1], [.field 2], 0⟩\nLEAN exampleB ⟨[], [], 3⟩\n"
	got, err := render("runner header\n" + data + "ok\n")
	if err != nil {
		t.Fatal(err)
	}
	for _, part := range []string{revision, "def exampleA : Body", "⟨[.view 1], [.field 2], 0⟩", "[exampleA, exampleB]"} {
		if !strings.Contains(string(got), part) {
			t.Errorf("missing %q in\n%s", part, got)
		}
	}
}

func TestRejectIncompleteOutput(t *testing.T) {
	for _, transcript := range []string{
		"ok\n",
		"LEAN bad ⟨[]\n",
		"LEAN accepted ⟨[], 1⟩\nLEAN unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nLINK unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nREGION unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nCALLBACK unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nVIEWCALL unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nCLEAN unknown ⟨[.unsupported], 0⟩",
		"LEAN accepted ⟨[], 1⟩\nTASK unknown ⟨[.unsupported], 0⟩",
		"LEAN wrong ⟨[\"raw source\"], 1⟩\n",
	} {
		if data, err := render(transcript); err == nil || len(data) != 0 {
			t.Errorf("expected no generated declarations for %q", transcript)
		}
	}
}

func TestSeparateEnvironments(t *testing.T) {
	got, err := render("LEAN leaf ⟨[], 0⟩\nLINK outer ⟨4, [1], ⟨[], 0⟩⟩\n" +
		"REGION scratch ⟨[], 4⟩\nCALLBACK repeat ⟨⟨[], 4⟩, []⟩\n")
	if err != nil {
		t.Fatal(err)
	}
	for _, expected := range []string{"def outer : Decl", "List Body :=\n  [leaf]", "List Decl :=\n  [outer]",
		"List Body :=\n  [scratch]", "List Procedure :=\n  [repeat]"} {
		if !strings.Contains(string(got), expected) {
			t.Errorf("missing %q in\n%s", expected, got)
		}
	}
}
