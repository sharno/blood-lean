package main

import (
	_ "embed"
	"errors"
	"fmt"
	"io/fs"
	"iter"
	"slices"
	"strconv"
	"strings"
)

//go:embed sources.tsv
var selections string

type correspondence uint8

const (
	identical correspondence = iota + 1
	relocated
	changed
	missing
)

type comparison func(string) correspondence

// A whole-file claim never survives inserted text, even when the original
// bytes still form a contiguous region of the file.
func whole(want string) comparison {
	return func(actual string) correspondence {
		if actual == want {
			return identical
		}
		return changed
	}
}

type region struct {
	start int
	lines []string
}

func (r region) at(lines []string, offset int) bool {
	return offset >= 0 && offset <= len(lines) && len(lines)-offset >= len(r.lines) &&
		slices.Equal(lines[offset:offset+len(r.lines)], r.lines)
}

// A relocated match is diagnostic only. Require complete lines in order,
// with no repetition of a match across two regions.
func (r region) next(lines []string) ([]string, bool) {
	for i := range lines {
		if r.at(lines, i) {
			return lines[i+len(r.lines):], true
		}
	}
	return nil, false
}

func sections(regions []region) comparison {
	return func(actual string) correspondence {
		lines := strings.SplitAfter(actual, "\n")
		if !slices.ContainsFunc(regions, func(r region) bool { return !r.at(lines, r.start-1) }) {
			return identical
		}
		remaining := lines
		for _, r := range regions {
			rest, found := r.next(remaining)
			if !found {
				return changed
			}
			remaining = rest
		}
		return relocated
	}
}

func interval(spec string) (int, int, error) {
	lower, upper, pair := strings.Cut(spec, "-")
	start, err := strconv.Atoi(lower)
	if err != nil || start < 1 || strconv.Itoa(start) != lower {
		return 0, 0, fmt.Errorf("invalid line %q", lower)
	}
	if !pair {
		return start, start, nil
	}
	end, err := strconv.Atoi(upper)
	if err != nil || end <= start || strconv.Itoa(end) != upper {
		return 0, 0, fmt.Errorf("invalid range %q", spec)
	}
	return start, end, nil
}

func selectText(spec, want string) (comparison, error) {
	if want == "" {
		return nil, errors.New("empty reference")
	}
	if spec == "*" {
		return whole(want), nil
	}
	lines := slices.Collect(strings.Lines(want))
	spans := strings.Split(spec, ",")
	regions := make([]region, len(spans))
	last := 0
	for i, span := range spans {
		first, end, err := interval(span)
		if err != nil {
			return nil, err
		}
		size := end - first + 1
		if first <= last || size > len(lines) {
			return nil, fmt.Errorf("invalid selection %q", spec)
		}
		regions[i] = region{first, lines[:size]}
		lines, last = lines[size:], end
	}
	if len(lines) != 0 {
		return nil, errors.New("unselected reference lines")
	}
	return sections(regions), nil
}

type sampleFile string
type sourceFile string

type excerpt struct {
	name  sampleFile
	file  sourceFile
	check comparison
}

type inventory []excerpt

func parseInventory(files fs.FS, data string) (inventory, error) {
	refs, err := fs.ReadDir(files, ".")
	if err != nil {
		return nil, err
	}
	rows := slices.Collect(strings.Lines(data))
	if len(rows) == 0 || len(rows) != len(refs) {
		return nil, fmt.Errorf("%d selections for %d upstream files", len(rows), len(refs))
	}
	out := make(inventory, len(rows))
	for i, line := range rows {
		row := strings.Split(strings.TrimSuffix(line, "\n"), "\t")
		if len(row) != 3 || row[0] != refs[i].Name() || !refs[i].Type().IsRegular() ||
			!fs.ValidPath(row[1]) || row[1] == "." || strings.ContainsAny(row[1], " :\r\x00") {
			return nil, fmt.Errorf("expected selection for %s, got %q", refs[i].Name(), line)
		}
		raw, err := fs.ReadFile(files, row[0])
		if err != nil {
			return nil, err
		}
		check, err := selectText(row[2], string(raw))
		if err != nil {
			return nil, fmt.Errorf("%s: %w", row[0], err)
		}
		out[i] = excerpt{sampleFile(row[0]), sourceFile(row[1]), check}
	}
	return out, nil
}

func (refs inventory) files() []sourceFile {
	return slices.Compact(slices.Sorted(func(yield func(sourceFile) bool) {
		for _, ref := range refs {
			if !yield(ref.file) {
				return
			}
		}
	}))
}

type results []correspondence

type differences struct {
	Relocated []sampleFile `json:"relocated,omitempty"`
	Changed   []sampleFile `json:"changed,omitempty"`
	Missing   []sampleFile `json:"missing,omitempty"`
}

func (refs inventory) describe(rs results) differences {
	names := func(state correspondence) iter.Seq[sampleFile] {
		return func(yield func(sampleFile) bool) {
			for i, ref := range refs {
				if rs[i] == state && !yield(ref.name) {
					return
				}
			}
		}
	}
	return differences{slices.Collect(names(relocated)), slices.Collect(names(changed)), slices.Collect(names(missing))}
}

func (refs inventory) archive(files fs.FS) (results, error) {
	rs := make(results, len(refs))
	for i, ref := range refs {
		raw, err := fs.ReadFile(files, string(ref.file))
		switch {
		case errors.Is(err, fs.ErrNotExist):
			rs[i] = missing
		case err != nil:
			return nil, err
		default:
			rs[i] = ref.check(string(raw))
		}
	}
	return rs, nil
}
