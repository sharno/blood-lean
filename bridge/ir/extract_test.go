package main

import (
	"slices"
	"testing"
)

func TestTargets(t *testing.T) {
	const a = "@export(\"a\") pub fn a() {}\n"
	const b = "@export(\"b\") pub fn b() {}\n"
	got, err := targets(b + a)
	if err != nil || !slices.Equal(got, []string{"a", "b"}) {
		t.Fatalf("unexpected names %v (%v)", got, err)
	}
	for _, src := range []string{"", a + a, a + "@export(\n", "@export(\"x\") pub fn y() {}"} {
		if _, err := targets(src); err == nil {
			t.Fatalf("accepted malformed export %q", src)
		}
	}
}

func TestDefinitions(t *testing.T) {
	const a = "define internal i64 @blood$probe_probe.a$id() {\n  ret i64 7\n}\n"
	const b = "define internal i64 @blood$probe_probe.b$id() {\n  unreachable\n}\n"
	const incomplete = "define internal i64 @blood$probe_probe.a$id() {\n"
	got, err := definitions([]string{"; unrelated\n" + b + "; more\n", a}, []string{"a", "b"})
	if err != nil || got != a+b {
		t.Fatalf("expected the original definitions in name order, got %q (%v)", got, err)
	}
	for _, test := range []struct {
		name  string
		input []string
	}{
		{"absent", []string{b}},
		{"ambiguous", []string{a, a}},
		{"truncated", []string{incomplete}},
		{"nested", []string{incomplete + b}},
	} {
		t.Run(test.name, func(t *testing.T) {
			if text, err := definitions(test.input, []string{"a"}); err == nil || text != "" {
				t.Fatalf("accepted %q", text)
			}
		})
	}
}
