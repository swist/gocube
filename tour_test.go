package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestTour checks the programs of A Tour of Go.
func TestTour(t *testing.T) {
	files, _ := filepath.Glob("tour/*.cube")
	if len(files) == 0 {
		t.Fatal("no programs")
	}
	for _, f := range files {
		t.Run(filepath.Base(f), func(t *testing.T) {
			src, err := os.ReadFile(f)
			if err != nil {
				t.Fatal(err)
			}
			check := goCheck
			if strings.Contains(string(src), "golang.org/") { // that isn't here to compile it with
				check = func(s string) error { _, _, err := process("t.cube", []byte(s)); return err }
			}
			if err := check(string(src)); err != nil {
				t.Error(err)
			}
		})
	}
}
