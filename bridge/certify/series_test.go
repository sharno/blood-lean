package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

func TestSeriesReplay(t *testing.T) {
	refs := inventory{{"pin", "source", whole("text")}}
	base := proofInputs{"scalars", "views", "llvm", "terms"}
	// Change each input separately, then return to the starting output.
	samples := []struct {
		rev    revision
		input  proofInputs
		proof  revision
		status correspondence
	}{
		{"a", base, "a", identical},
		{"b", base, "a", relocated},
		{"c", proofInputs{"S", "views", "llvm", "terms"}, "c", changed},
		{"d", proofInputs{"scalars", "V", "llvm", "terms"}, "d", missing},
		{"e", proofInputs{"scalars", "views", "I", "terms"}, "e", identical},
		{"f", proofInputs{"scalars", "views", "llvm", "L"}, "f", changed},
		{"g", base, "a", identical},
	}
	root := t.TempDir()
	out := func(r revision) string { return filepath.Join(root, string(r)) }
	commits := make([]revision, len(samples))
	rows := make([]results, len(samples))
	for i, v := range samples {
		commits[i], rows[i] = v.rev, results{v.status}
	}
	builds := 0
	build := func(r revision, dir string) (nativeEvidence, error) {
		if builds >= len(samples) || samples[builds].rev != r || dir != out(r) {
			t.Fatalf("unexpected build %s at %s", r, dir)
		}
		sample := samples[builds]
		builds++
		return nativeEvidence{"compiler-" + string(r), sample.input}, nil
	}
	verify := func(dir string) (proofReport, error) {
		for _, s := range samples {
			if dir == out(s.rev) && s.proof == s.rev {
				return proofReport{RevisionTheorems: 4}, nil
			}
		}
		t.Fatalf("unexpected replay %s", dir)
		return proofReport{}, nil
	}
	got, err := refs.checkSeries(commits, rows, out, build, verify)
	if err != nil || got.ProofRuns != 5 || len(got.Revisions) != len(samples) || builds != len(samples) {
		t.Fatalf("series %#v %v", got, err)
	}
	for i, entry := range got.Revisions {
		v := samples[i]
		if entry.Commit != v.rev || entry.ProofRevision != v.proof || entry.Evidence != out(v.rev) || entry.Compiler != "compiler-"+string(v.rev) || entry.Proofs.RevisionTheorems != 4 {
			t.Errorf("entry %#v", entry)
		}
		for name, want := range map[string]string{
			"source-revision": string(v.rev) + "\n", "Revision.lean": v.input.module,
			"Functions.ll": v.input.functions, "Modules.hex": v.input.scalars, "Views.hex": v.input.views,
		} {
			actual, err := os.ReadFile(filepath.Join(entry.Evidence, name))
			if err != nil || string(actual) != want {
				t.Errorf("file %s @ %s: %q %v", name, v.rev, actual, err)
			}
		}
	}
	if !slices.Equal(got.Revisions[1].PinnedSources.Relocated, []sampleFile{"pin"}) || !slices.Equal(got.Revisions[3].PinnedSources.Missing, []sampleFile{"pin"}) {
		t.Fatal("lost per-revision differences")
	}
	raw, err := json.Marshal(got.Revisions[1])
	if err != nil || !bytes.Contains(raw, []byte(`"proof_revision":"a"`)) || !bytes.Contains(raw, []byte(`"revision":"b"`)) {
		t.Errorf("missing provenance %s %v", raw, err)
	}
}

func TestSeriesStopsAtFailure(t *testing.T) {
	refs := inventory{{"pin", "source", whole("text")}}
	denied := errors.New("refused")
	good := nativeEvidence{"compiler", proofInputs{"s", "v", "f", "m"}}
	native := func(rev revision, _ string) (nativeEvidence, error) {
		if rev == "b" {
			return nativeEvidence{}, denied
		}
		return good, nil
	}
	pass := func(string) (proofReport, error) { return proofReport{RevisionTheorems: 4}, nil }
	fail := func(string) (proofReport, error) { return proofReport{}, denied }
	for _, verify := range []verifyRevision{pass, fail} {
		root := t.TempDir()
		result, err := refs.checkSeries([]revision{"a", "b", "c"}, []results{{identical}, {changed}, {missing}},
			func(r revision) string { return filepath.Join(root, string(r)) }, native, verify)
		if !errors.Is(err, denied) || len(result.Revisions) != 0 || result.ProofRuns != 0 {
			t.Errorf("failed series %#v %v", result, err)
		}
		if _, err := os.Stat(filepath.Join(root, "c")); !os.IsNotExist(err) {
			t.Errorf("continued after failure %v", err)
		}
	}
	seen := make(verifiedPrograms)
	if _, err := seen.certify("a", t.TempDir(), good.program, fail); !errors.Is(err, denied) || len(seen) != 0 {
		t.Fatal("retained failed proof")
	}
	fresh, err := seen.certify("b", t.TempDir(), good.program, pass)
	if err != nil || fresh.ProofRevision != "b" {
		t.Fatalf("fresh proof %#v %v", fresh, err)
	}
}

func TestSeriesRefusesStaleOutput(t *testing.T) {
	refs := inventory{{"pin", "source", whole("text")}}
	existing := t.TempDir()
	out := func(revision) string { return existing }
	reject := func(revision, string) (nativeEvidence, error) {
		t.Fatal("built from invalid inputs")
		return nativeEvidence{}, nil
	}
	for _, rows := range [][]results{nil, {{0}}, {{identical}}} {
		if _, err := refs.checkSeries([]revision{"a"}, rows, out, reject, verifyEvidence); err == nil {
			t.Error("accepted missing observations or pre-existing evidence")
		}
	}
}
