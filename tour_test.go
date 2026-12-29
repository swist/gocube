package main

import (
	"os"
	"path/filepath"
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
			if err := goCheck(string(src)); err != nil {
				t.Error(err)
			}
		})
	}
}
