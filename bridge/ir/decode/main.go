// Decode Blood's LLVM subset into closed Lean terms. This is a convenience
// for producing proof inputs. The kernel checks that printing the terms
// reproduces the input definitions byte for byte.
package main

import (
	"fmt"
	"io"
	"os"
	"regexp"
	"strconv"
	"strings"
)

const local = `%([a-zA-Z_][a-zA-Z0-9_]*)`
const operand = `(%[a-zA-Z_][a-zA-Z0-9_]*|[0-9]+)`

var header = regexp.MustCompile(`^define internal fastcc noundef i64 @blood\$probe_probe\.([a-z][a-zA-Z0-9_]*)\$([0-9a-f]{32})\((.*)\) inlinehint(.*) #0 \{$`)
var label = regexp.MustCompile(`^([a-zA-Z_][a-zA-Z0-9_]*):$`)

var signatures = map[string]string{
	"i64 noundef %arg_0":                     ".unary",
	"i64 noundef %arg_0, i64 noundef %arg_1": ".binary",
	"ptr noalias readonly nocapture align 8 %arg_0_ptr, i64 noundef %arg_0_len, i64 noundef %arg_1": ".slice",
}
var attributes = map[string]string{
	"":          ".plain",
	" align 64": ".aligned",
	" nofree nosync memory(argmem: read) willreturn mustprogress": ".pure",
}

func word(token string) string {
	if name, reg := strings.CutPrefix(token, "%"); reg {
		return "(.reg " + strconv.Quote(name) + ")"
	}
	return "(.lit " + token + ")"
}

// Each rule is anchored. Capture groups contain only identifiers, exact
// opcodes and decimal literals, never arbitrary snippets of Lean.
type rule struct {
	re     *regexp.Regexp
	render func([]string) string
}

func syntax(pattern string, render func([]string) string) rule {
	return rule{regexp.MustCompile("^  " + pattern + "$"), render}
}

var operations = map[string]string{
	"add": "(.arith .add .modular)", "sub": "(.arith .sub .modular)", "mul": "(.arith .mul .modular)",
	"add nuw": "(.arith .add .nuw)", "sub nuw": "(.arith .sub .nuw)", "mul nuw": "(.arith .mul .nuw)",
	"udiv": ".udiv", "urem": ".urem", "shl": ".shl", "lshr": ".lshr", "and": ".bitAnd", "or": ".bitOr", "xor": ".xor",
}

var instructions = []rule{
	syntax(local+` = alloca i64, align 8`, func(m []string) string { return fmt.Sprintf(".alloca %q", m[1]) }),
	syntax(`store i64 `+operand+`, ptr `+local+`, align 8`, func(m []string) string {
		return fmt.Sprintf(".store %s %q", word(m[1]), m[2])
	}),
	syntax(local+` = load i64, ptr `+local+`, align 8`, func(m []string) string {
		return fmt.Sprintf(".load %q %q", m[1], m[2])
	}),
	syntax(local+` = ([a-z]+(?: nuw)?) i64 `+operand+`, `+operand, func(m []string) string {
		op, ok := operations[m[2]]
		if !ok {
			return ""
		}
		return fmt.Sprintf(".binary %q %s %s %s", m[1], op, word(m[3]), word(m[4]))
	}),
	syntax(local+` = icmp (eq|ugt|uge|ule) i64 `+operand+`, `+operand, func(m []string) string {
		return fmt.Sprintf(".compare %q .%s %s %s", m[1], m[2], word(m[3]), word(m[4]))
	}),
	syntax(local+` = call \{ i64, i1 \} @llvm\.u(add|sub|mul)\.with\.overflow\.i64\(i64 `+operand+`, i64 `+operand+`\)`, func(m []string) string {
		return fmt.Sprintf(".checked %q .%s %s %s", m[1], m[2], word(m[3]), word(m[4]))
	}),
	syntax(local+` = extractvalue \{ i64, i1 \} `+local+`, ([01])`, func(m []string) string {
		return fmt.Sprintf(".extract %q %q .%s", m[1], m[2], map[string]string{"0": "sum", "1": "carry"}[m[3]])
	}),
	syntax(`call void @llvm\.assume\(i1 `+local+`\)`, func(m []string) string {
		return fmt.Sprintf(".assume %q", m[1])
	}),
	syntax(local+` = getelementptr inbounds i64, ptr `+local+`, i64 `+operand, func(m []string) string {
		return fmt.Sprintf(".element %q %q %s", m[1], m[2], word(m[3]))
	}),
}

var endings = []rule{
	syntax(`br label `+local, func(m []string) string { return fmt.Sprintf(".jump %q", m[1]) }),
	syntax(`br i1 `+local+`, label `+local+`, label `+local+`(, !prof !0)?`, func(m []string) string {
		weight := map[string]string{"": ".plain", ", !prof !0": ".cold"}[m[4]]
		return fmt.Sprintf(".branch %q %q %q %s", m[1], m[2], m[3], weight)
	}),
	syntax(`ret i64 `+operand, func(m []string) string { return ".ret " + word(m[1]) }),
}

func apply(rules []rule, line string) (string, error) {
	for _, r := range rules {
		if groups := r.re.FindStringSubmatch(line); groups != nil {
			if term := r.render(groups); term != "" {
				return term, nil
			}
		}
	}
	return "", fmt.Errorf("unsupported instruction %q", line)
}

func trap(line, suffix string) (string, error) {
	site := `\(ptr @\.site_\.fn_` + suffix + `_([0-9]+)`
	return apply([]rule{
		syntax(`call void @__blood_trap_(integer_overflow|division_by_zero|shift_out_of_bounds)`+site+`\) #1`, func(m []string) string {
			kind := map[string]string{"integer_overflow": "overflow", "division_by_zero": "division", "shift_out_of_bounds": "shift"}[m[1]]
			return fmt.Sprintf(".trap .%s %s", kind, m[2])
		}),
		syntax(`call void @__blood_trap_bounds`+site+`, i64 `+operand+`, i64 `+operand+`\) #1`, func(m []string) string {
			return fmt.Sprintf(".trap (.bounds %s %s) %s", word(m[2]), word(m[3]), m[1])
		}),
	}, line)
}

func block(lines []string, suffix string) (string, error) {
	if len(lines) < 2 {
		return "", fmt.Errorf("missing block or terminator")
	}
	parts := label.FindStringSubmatch(lines[0])
	if parts == nil {
		return "", fmt.Errorf("expected block label, found %q", lines[0])
	}
	last := len(lines) - 1
	var term string
	var err error
	if lines[last] == "  unreachable" {
		if last < 2 {
			return "", fmt.Errorf("missing trap before unreachable")
		}
		last--
		term, err = trap(lines[last], suffix)
	} else {
		term, err = apply(endings, lines[last])
	}
	if err != nil {
		return "", err
	}
	code := make([]string, last-1)
	for i, line := range lines[1:last] {
		instr, err := apply(instructions, line)
		if err != nil {
			return "", err
		}
		code[i] = instr
	}
	return fmt.Sprintf("⟨%q, [%s],\n        %s⟩", parts[1], strings.Join(code, ",\n        "), term), nil
}

func function(lines []string) (string, string, error) {
	if len(lines) < 3 {
		return "", "", fmt.Errorf("truncated function")
	}
	parts := header.FindStringSubmatch(lines[0])
	if parts == nil {
		return "", "", fmt.Errorf("invalid function header %q", lines[0])
	}
	name, suffix := parts[1], parts[2]
	abi, okABI := signatures[parts[3]]
	attrs, okAttrs := attributes[parts[4]]
	if !okABI || !okAttrs {
		return "", "", fmt.Errorf("unsupported signature for %s", name)
	}
	var blocks []string
	start := 1
	for i := 2; i <= len(lines); i++ {
		if i < len(lines) && !label.MatchString(lines[i]) {
			continue
		}
		body, err := block(lines[start:i], suffix)
		if err != nil {
			return "", "", fmt.Errorf("%s: %w", name, err)
		}
		blocks = append(blocks, body)
		start = i
	}
	term := fmt.Sprintf("⟨%q, %q, %s, %s,\n    [%s]⟩", name, suffix, abi, attrs, strings.Join(blocks, ",\n     "))
	return name, term, nil
}

type definition struct {
	name, term string
}

func decode(input string) ([]definition, error) {
	functions := strings.Split(input, "}\n")
	if len(functions) < 2 || functions[len(functions)-1] != "" {
		return nil, fmt.Errorf("missing final definition boundary")
	}
	entries := make([]definition, len(functions)-1)
	seen := make(map[string]bool)
	for i, src := range functions[:len(entries)] {
		name, term, err := function(strings.Split(strings.TrimSuffix(src, "\n"), "\n"))
		if err != nil {
			return nil, err
		}
		if seen[name] {
			return nil, fmt.Errorf("duplicate function %s", name)
		}
		seen[name] = true
		entries[i] = definition{name, term}
	}
	return entries, nil
}

func batch(input string) (string, error) {
	entries, err := decode(input)
	if err != nil {
		return "", err
	}
	terms := make([]string, len(entries))
	for i, entry := range entries {
		terms[i] = entry.term
	}
	return "[" + strings.Join(terms, ",\n ") + "]\n", nil
}

func render(input string) (string, error) {
	entries, err := decode(input)
	if err != nil {
		return "", err
	}
	var out strings.Builder
	out.WriteString("import Blood.LLVM.Syntax\n\n-- Generated by bridge/ir/decode/main.go.\nnamespace Blood.LLVM.Sample\n")
	names := make([]string, len(entries))
	for i, entry := range entries {
		names[i] = entry.name
		fmt.Fprintf(&out, "\n/-- Emitted definition of %s. -/\ndef %s : Function :=\n  %s\n", entry.name, entry.name, entry.term)
	}
	out.WriteString("\n/-- All definitions in extraction order. -/\ndef emitted : List Function :=\n  [" + strings.Join(names, ",\n   ") + "]\n\nend Blood.LLVM.Sample\n")
	return out.String(), nil
}

func output(input string, args []string) (string, error) {
	if len(args) == 0 {
		return render(input)
	}
	if len(args) == 1 && args[0] == "--batch" {
		return batch(input)
	}
	return "", fmt.Errorf("usage: go run bridge/ir/decode/main.go [--batch]")
}

func main() {
	input, err := io.ReadAll(os.Stdin)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	result, err := output(string(input), os.Args[1:])
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	if _, err := fmt.Print(result); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
