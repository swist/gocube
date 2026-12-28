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
func SumAll(ctx context.Context, paths []string, workers int) (map[string]string, error) {
	ctx, cancel := context.WithCancel(ctx)
	defer cancel()
	return sumAll(job{ctx, cancel}, paths, max(workers, 1))
}

// job is a context that can be stopped.
type job struct {
	context.Context
	cancel context.CancelFunc
}

func (j job) stop() { j.cancel() }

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
