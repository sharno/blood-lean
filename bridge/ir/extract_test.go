package main

import "testing"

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
