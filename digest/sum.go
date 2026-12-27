package digest

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"io"
	"os"
)

// SumAll returns the SHA-256 of each file, by path. It reads several files at once, and
// stops at the first error.
//
// This is ordinary Go, so nobody checks that it calls cancel.
func SumAll(ctx context.Context, paths []string, workers int) (map[string]string, error) {
	ctx, cancel := context.WithCancel(ctx)
	defer cancel()
	return sumAll(ctx, paths, max(workers, 1))
}

func sumFile(path string) (string, error) {
	f, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer f.Close()

	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}
