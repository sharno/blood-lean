package main

import (
	"bytes"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"testing/fstest"
)

func TestSelection(t *testing.T) {
	for _, sample := range []struct {
		span, want, got string
		outcome         correspondence
	}{
		{"*", "x\ny", "x\ny", identical},
		{"*", "x\ny", "x\ny\n", changed},
		{"2-3,5", "a\nb\nc\n", "other\na\nb\nother\nc\nmore\n", identical},
		{"2-3,5", "a\nb\nc\n", "a\nb\naddition\naddition\nc\n", relocated},
		{"2-3,5", "a\nb\nc\n", "a\nx\nb\nc\n", changed},
		{"1,3", "a\na\n", "x\na\ny\n", changed},
		{"1,3", "a\nb\n", "b\na\n", changed},
		{"1", "x\n", "otherx\n", changed},
		{"1", "x\n", "x", changed},
		{"1", "x\n", "", changed},
		{"2", "x", "a\nx", identical},
	} {
		check, err := selectText(sample.span, sample.want)
		if err != nil {
			t.Fatal(err)
		}
		if got := check(sample.got); got != sample.outcome {
			t.Errorf("%#v returned %v", sample, got)
		}
	}
	for _, spec := range []string{"", "1", "1-3", "-1,4", "2-1", "1-2,2", "1-1,3", "1,1", "2,1", "1,02", "1,2,", "0,1", "+1,2", "1-18446744073709551616"} {
		if _, err := selectText(spec, "one\ntwo\n"); err == nil {
			t.Errorf("accepted %q", spec)
		}
	}
	if _, err := selectText("*", ""); err == nil {
		t.Fatal("empty reference")
	}
}

func TestInventory(t *testing.T) {
	if _, err := parseInventory(os.DirFS("../upstream"), selections); err != nil {
		t.Fatal(err)
	}
	source := fstest.MapFS{
		"a": {Data: []byte("hello\n")},
		"b": {Data: []byte("world\n")},
		"c": {Data: []byte("other\n")},
	}
	const s = "a\tf\t1\nb\tf\t2\nc\tg\t*\n"
	refs, err := parseInventory(source, s)
	if err != nil || !slices.Equal(refs.files(), []sourceFile{"f", "g"}) {
		t.Fatalf("inventory %v, %v", refs, err)
	}
	rs, err := refs.archive(fstest.MapFS{"f": {Data: []byte("hello\ngoodbye\n")}})
	if err != nil || !slices.Equal(rs, results{identical, changed, missing}) {
		t.Fatalf("results %v, %v", rs, err)
	}
	for _, bad := range []string{"", s + "\n", s[:len(s)-6], strings.Replace(s, "a\t", "b\t", 1), strings.Replace(s, "f\t", "../f\t", 1), strings.Replace(s, "g\t", "\t", 1)} {
		if _, err := parseInventory(source, bad); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
}

func TestObjectIdentity(t *testing.T) {
	const hash = "1234567890123456789012345678901234567890"
	if _, err := chain(hash, hash, ""); err != nil {
		t.Fatal(err)
	}
	for _, log := range []string{"", hash + " second-parent " + hash + "\n", "bad " + hash + "\n"} {
		if _, err := chain(hash, "new", log); err == nil {
			t.Errorf("accepted %q", log)
		}
	}
	for _, line := range []string{"", hash + " tree 040000", hash + " blob 120000", "other missing", "bad blob 100644"} {
		if _, err := parseVersion("commit:path", line); err == nil {
			t.Errorf("accepted %q", line)
		}
	}
	refs := inventory{{"a", "x", whole("x")}}
	for _, rows := range [][]results{nil, {}, {{}}, {{0}}, {{missing + 1}}, {{identical, identical}}} {
		if _, err := refs.report([]revision{"commit"}, rows); err == nil {
			t.Errorf("accepted %v", rows)
		}
	}
}

// Real Git objects catch omissions across deletions, restorations and
// repeated blobs. The final tree agrees with the first. The middle does not.
func TestRevisionScan(t *testing.T) {
	dir := t.TempDir()
	git := func(args ...string) string {
		t.Helper()
		cmd := exec.Command("git", args...)
		cmd.Dir = dir
		cmd.Env = append(os.Environ(), "GIT_AUTHOR_NAME=Test", "GIT_COMMITTER_NAME=Test", "GIT_AUTHOR_EMAIL=test@example.org", "GIT_COMMITTER_EMAIL=test@example.org", "GIT_AUTHOR_DATE=2000-01-01T00:00:00Z", "GIT_COMMITTER_DATE=2000-01-01T00:00:00Z", "GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null")
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("git %v: %v: %s", args, err, out)
		}
		return strings.TrimSpace(string(out))
	}
	git("init", "--quiet", "-b", "main")
	write := func(body string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, "code"), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
		git("add", "code")
	}
	commit := func() string {
		git("commit", "--allow-empty", "-m", "version", "--quiet")
		return git("rev-parse", "HEAD")
	}
	write("a\nb\n")
	start := commit()
	commit()
	write("p\na\nb\n")
	commit()
	write("a\nx\n")
	commit()
	git("rm", "code")
	commit()
	write("a\nb\n")
	end := commit()
	repo := repository(dir)
	ids, err := repo.history(start, "main")
	if err != nil || len(ids) != 6 || string(ids[5]) != end {
		t.Fatalf("history %v, %v", ids, err)
	}
	if _, err := repo.history(end, start); err == nil {
		t.Fatal("reversed history")
	}
	refs, err := parseInventory(fstest.MapFS{"a": {Data: []byte("a\n")}, "b": {Data: []byte("b\n")}}, "a\tcode\t1\nb\tcode\t2\n")
	if err != nil {
		t.Fatal(err)
	}
	t.Run("stable release", func(t *testing.T) {
		// Pin an annotated tag behind the default branch. A branch of the
		// same name must never count as a release.
		git("branch", "v1.0.0", end)
		if _, err := refs.release(repo, "v1.0.0", revision(end)); err == nil {
			t.Fatal("accepted an untagged branch")
		}
		git("tag", "-a", "v1.0.0", "-m", "release", start)
		batch, err := refs.release(repo, "v1.0.0", revision(start))
		if err != nil || !slices.Equal(batch.commits, []revision{revision(start)}) {
			t.Fatalf("pinned tag resolved to %v, %v", batch.commits, err)
		}
		git("tag", "-f", "v1.0.0", end)
		report, err := batch.report()
		if err != nil || report.From != revision(start) || report.Exact != 1 {
			t.Fatalf("moving the tag changed the prepared batch: %v, %v", report, err)
		}
		if _, err := refs.release(repo, "v1.0.0", revision(start)); err == nil {
			t.Fatal("accepted a moved tag with identical sources")
		}
		for _, rev := range ids[2:5] {
			git("tag", "-f", "v1.0.0", string(rev))
			if _, err := refs.release(repo, "v1.0.0", rev); !errors.Is(err, errSourceMismatch) {
				t.Errorf("expected source drift at %s, got %v", rev, err)
			}
		}
	})
	rows, err := refs.inspect(repo, ids)
	if err != nil {
		t.Fatal(err)
	}
	report, err := refs.report(ids, rows)
	if err != nil || report.Exact != 3 || len(report.Transitions) != 5 ||
		!slices.Equal(report.Transitions[1].Relocated, []sampleFile{"a", "b"}) ||
		!slices.Equal(report.Transitions[2].Changed, []sampleFile{"b"}) ||
		!slices.Equal(report.Transitions[3].Missing, []sampleFile{"a", "b"}) ||
		report.Transitions[4].Revision != revision(end) {
		t.Fatalf("report %#v, %v", report, err)
	}
	t.Chdir("../..")
	var result bytes.Buffer
	if err := run([]string{"range", dir, start, end}, &result); !errors.Is(err, errSourceMismatch) || result.Len() == 0 {
		t.Fatalf("drift should return findings plus failure: %s, %v", result.String(), err)
	}
}
