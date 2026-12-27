package digest

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"testing"
	"time"
)

func files(t *testing.T, n int) (paths []string) {
	dir := t.TempDir()
	for i := range n {
		path := filepath.Join(dir, fmt.Sprint(i))
		if err := os.WriteFile(path, []byte(fmt.Sprint(i)), 0o644); err != nil {
			t.Fatal(err)
		}
		paths = append(paths, path)
	}
	return paths
}

// That every file is there can't be proved yet, so this tests it.
func TestSumAll(t *testing.T) {
	paths := files(t, 200)
	for _, workers := range []int{0, 1, 8, 300} {
		sums, err := SumAll(t.Context(), paths, workers)
		if err != nil || len(sums) != len(paths) {
			t.Fatalf("%d workers: %d sums, %v", workers, len(sums), err)
		}
		// printf 7 | sha256sum
		if want := "7902699be42c8a8e46fbbb4501726517e86b22c56a189f7625a6da49081b2451"; sums[paths[7]] != want {
			t.Errorf("got %s, want %s", sums[paths[7]], want)
		}
	}
}

// The checker says nothing about goroutines that wait for ever, so this looks for them.
func TestNothingLeftRunning(t *testing.T) {
	paths := append([]string{"missing"}, files(t, 200)...)
	before := runtime.NumGoroutine()
	if _, err := SumAll(t.Context(), paths, 8); !errors.Is(err, fs.ErrNotExist) {
		t.Fatal(err)
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := SumAll(ctx, paths[1:], 8); !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}
	for range 200 {
		if runtime.NumGoroutine() <= before {
			return
		}
		time.Sleep(10 * time.Millisecond)
	}
	t.Errorf("%d goroutines are still there, and %d at first", runtime.NumGoroutine(), before)
}
