// Command export renders a single compiler fixture from the pinned archive.
package main

import (
	"fmt"
	"os"

	"github.com/sharno/blood-lean/bridge/internal/probe"
)

func main() {
	if len(os.Args) < 2 || len(os.Args) > 3 {
		fmt.Fprintln(os.Stderr, "usage: go run bridge/export.go /path/to/blood [--paths|--types|--ownership|--bir|--vacancies|--stores|--inference|--intern|probes.txt]")
		os.Exit(2)
	}
	data, err := probe.Export(os.Args[1], os.Args[2:])
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	if _, err := os.Stdout.Write(data); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
