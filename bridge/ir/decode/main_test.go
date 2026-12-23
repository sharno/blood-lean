package main

import (
	"os"
	"strings"
	"testing"
)

const sample = "define internal fastcc noundef i64 @blood$probe_probe.inc$0123456789abcdef0123456789abcdef(i64 noundef %arg_0) inlinehint #0 {\nentry:\n  %dst = add nuw i64 %arg_0, 1\n  ret i64 %dst\n}\n"

func TestRender(t *testing.T) {
	out, err := render(sample)
	if err != nil || !strings.Contains(out, `.binary "dst" (.arith .add .nuw) (.reg "arg_0") (.lit 1)`) {
		t.Fatalf("lost flags or operands: %s (%v)", out, err)
	}
}

func TestRejectInvalid(t *testing.T) {
	for _, bad := range []string{
		"", sample + sample, strings.TrimSuffix(sample, "}\n"),
		strings.ReplaceAll(sample, "add nuw", "add nsw"),
		strings.ReplaceAll(sample, "i64 %arg_0", "i32 %arg_0"),
		strings.ReplaceAll(sample, "ret i64 %dst", "unreachable"),
		strings.ReplaceAll(sample, "ret i64 %dst", "call void @unsupported()"),
		strings.ReplaceAll(sample, "entry:", "entry: injected"),
		strings.ReplaceAll(sample, "inlinehint", "alwaysinline"),
		strings.ReplaceAll(sample, "arg_0, 1", "arg_0, 1 !dbg !0"),
		strings.ReplaceAll(sample, "  ret i64 %dst\n", ""),
	} {
		if got, err := render(bad); err == nil || got != "" {
			t.Fatalf("accepted malformed definition %q", bad)
		}
	}
}

func TestCheckedInTerms(t *testing.T) {
	input, err := os.ReadFile("../functions.ll")
	if err != nil {
		t.Fatal(err)
	}
	got, err := render(string(input))
	if err != nil {
		t.Fatal(err)
	}
	terms, err := os.ReadFile("../../../Tests/Emitted.lean")
	if err != nil {
		t.Fatal(err)
	}
	if string(terms) != got {
		t.Fatal("refresh Tests/Emitted.lean")
	}
}
