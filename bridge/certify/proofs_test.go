package main

import (
	"bytes"
	"slices"
	"strings"
	"testing"
	"testing/fstest"
)

const auditExample = `{
 "modules":["Blood","Blood.Main","Tests","Tests.Example"],
 "declarations":5,
 "axioms":["Classical.choice","Quot.sound","propext"],
 "blood":["Blood.Main.correct","_private.Blood.Main.0.aux"],
 "tests":["Example.output"]
}`

func sample(t *testing.T) verifiedRoots {
	t.Helper()
	a, err := decode[audit]([]byte(auditExample))
	if err != nil {
		t.Fatal(err)
	}
	r, err := a.verify([]string{"Blood", "Blood.Main", "Tests", "Tests.Example"})
	if err != nil {
		t.Fatal(err)
	}
	return r
}

func TestManifest(t *testing.T) {
	roots := sample(t)
	if !slices.Equal(roots.names, []string{"Blood.Main.correct", "Example.output", "_private.Blood.Main.0.aux"}) {
		t.Fatalf("theorem names %v", roots.names)
	}
	for _, bad := range []string{
		strings.Replace(auditExample, "Classical.choice", "sorryAx", 1),
		strings.Replace(auditExample, "5", "2", 1),
		strings.Replace(auditExample, "_private.Blood.Main.0.aux", "Blood.Main.correct", 1),
		strings.Replace(auditExample, "Example.output", "Blood.Main.correct", 1),
		strings.Replace(auditExample, `"Example.output"`, "", 1),
		strings.Replace(auditExample, `"Tests.Example"`, `"Tests.Deleted"`, 1),
		strings.Replace(auditExample, `"declarations"`, `"unused":1,"declarations"`, 1),
		auditExample + "{}",
	} {
		a, err := decode[audit]([]byte(bad))
		if err == nil {
			if _, err := a.verify(roots.manifest.Modules); err == nil {
				t.Errorf("accepted invalid selection: %s", bad)
			}
		}
	}
}

func TestSourceInventory(t *testing.T) {
	tree := fstest.MapFS{
		"Blood.lean": {}, "Tests.lean": {}, "Blood/Compiler/Check.lean": {},
		"Tests/Control.lean": {}, "Tests/Program.blood": {}, "bridge/Extra.lean": {},
	}
	names, err := sourceNames(tree)
	want := []string{"Blood", "Blood.Compiler.Check", "Tests", "Tests.Control"}
	if err != nil || !slices.Equal(names, want) {
		t.Fatalf("got %v, %v", names, err)
	}
	if _, err := sourceNames(fstest.MapFS{}); err == nil {
		t.Fatal("missing sources")
	}
	const lines = "replaying Tests.Control\nreplaying Blood.Compiler.Check\nreplaying Blood\nreplaying Tests\n"
	if err := matchingModules(slices.Sorted(replayNames(lines)), names); err != nil {
		t.Fatal(err)
	}
	for _, bad := range []string{
		strings.TrimPrefix(lines, "replaying Tests.Control\n"),
		lines + "replaying Blood.Compiler.Check\n",
		lines + "replaying Blood.Deleted\n",
		"",
	} {
		if err := matchingModules(slices.Sorted(replayNames(bad)), names); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
}

func TestReceipt(t *testing.T) {
	roots := sample(t)
	const result = "theorem Blood.Main.correct.{u} :\n  True\n" +
		"theorem Example.output :\n  True\n" +
		"theorem _private.Blood.Main.0.aux (n : Nat) :\n  True\n" +
		"axiom propext : True\n\nChecked 51 declarations with no errors\n"
	n, err := roots.receipt(result)
	if err != nil || n != 51 {
		t.Fatalf("closure size %d (%v)", n, err)
	}
	for _, bad := range []string{
		"", "Checked 51 declarations with no errors\n",
		strings.Replace(result, "Example.output", "Blood.Main.correct", 1),
		strings.Replace(result, "theorem _private", "def _private", 1),
		strings.Replace(result, "Checked 51", "Checked 2", 1),
		strings.Replace(result, "no errors", "one error", 1),
		result + "theorem Other : True\n",
	} {
		if _, err := roots.receipt(bad); err == nil {
			t.Errorf("accepted incomplete export: %q", bad)
		}
	}
}

func TestUsage(t *testing.T) {
	var out bytes.Buffer
	for _, args := range [][]string{nil, {"unverified"}, {"proofs", "unknown"}} {
		if err := run(args, &out); err == nil || out.Len() != 0 {
			t.Errorf("unexpected success for %q", args)
		}
	}
}
