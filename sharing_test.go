package main

import (
	"strings"
	"testing"
)

const sharing = cancelling + `checked func Give(ctx context.Context, out chan<- int) requires sends(out) { select { case out <- 1: case <-ctx.Done(): } }
checked func GiveAll(ctx context.Context, in <-chan int, out chan<- int) requires sends(out) { for x := range in { select { case out <- x: case <-ctx.Done(): return } } }
checked func Spam(ctx context.Context, out chan<- int) requires sends(out) { for { select { case out <- 1: case <-ctx.Done(): return } } }
checked func Deeper(ctx context.Context, out chan<- int) requires sends(out) { step(); Give(ctx, out) }
checked func GiveOr(ctx context.Context, a, b chan<- int) requires sends(a) && sends(b) { select { case a <- 1: case b <- 1: case <-ctx.Done(): } }
checked func Upto(ctx context.Context, n int) <-chan int { out := make(chan int); go func() { defer close(out); for i := range n { select { case out <- i: case <-ctx.Done(): return } } }(); return out }
checked func Merge(ctx context.Context, a, b <-chan int) <-chan int { out := make(chan int); var wg sync.WaitGroup; wg.Go(func() { GiveAll(ctx, a, out) }); wg.Go(func() { GiveAll(ctx, b, out) }); go func() { wg.Wait(); close(out) }(); return out }
pure type Two struct { mu sync.Mutex; n int }
`

// TestSharedSenders is about senders that share a WaitGroup, and a receiver who may leave.
func TestSharedSenders(t *testing.T) {
	const (
		give   = `select { case out <- 1: case <-ctx.Done(): }`
		closer = `go func() { wg.Wait(); close(out) }(); `
		some   = `for range out { if ready() { return } }`
		start  = `out := make(chan int); var wg sync.WaitGroup; `
	)
	for name, src := range map[string]string{
		"one":                 start + `wg.Go(func() { ` + give + ` }); ` + closer + some,
		"several":             start + `for range 4 { wg.Go(func() { ` + give + ` }) }; ` + closer + some,
		"in a call":           start + `for range 4 { wg.Go(func() { Give(ctx, out) }) }; ` + closer + some,
		"in a call in a call": start + `for range 4 { wg.Go(func() { Deeper(ctx, out) }) }; ` + closer + some,
		"different ones":      start + `wg.Go(func() { ` + give + ` }); wg.Go(func() { Give(ctx, out) }); if ready() { wg.Go(func() { Deeper(ctx, out) }) }; ` + closer + some,
		"that pass on":        start + `in := Upto(ctx, 9); for range 4 { wg.Go(func() { for x := range in { select { case out <- x: case <-ctx.Done(): return } } }) }; ` + closer + some,
		"merge":               `for range Merge(ctx, Upto(ctx, 9), Upto(ctx, 9)) { if ready() { return } }`,
		"merged twice":        `for range Merge(ctx, Merge(ctx, Upto(ctx, 9), Upto(ctx, 9)), Upto(ctx, 9)) { if ready() { return } }`,
		"to the end":          `for range Merge(ctx, Upto(ctx, 9), Upto(ctx, 9)) { }`,
		"for ever, one value": start + `for range 4 { wg.Go(func() { Spam(ctx, out) }) }; ` + closer + `<-out`,
		"for ever, may leave": start + `wg.Go(func() { Spam(ctx, out) }); ` + closer + `for { <-out; if ready() { return }; break }`,
		"two channels":        start + `b := make(chan int); for range 4 { wg.Go(func() { GiveOr(ctx, out, b) }) }; go func() { wg.Wait(); close(out); close(b) }(); go func() { for range b { } }(); ` + some,
		"done after":          start + `done := make(chan struct{}); go func() { defer close(done); ` + some + ` }(); wg.Go(func() { Give(ctx, out) }); ` + closer + `<-done`,
		"every round":         `for range 3 { ` + start + `wg.Go(func() { Give(ctx, out) }); ` + closer + `for range out { if ready() { break } } }`,
	} {
		src = sharing + "checked func F() { " + newCtx + "defer cancel(); " + src + " }"
		if err := goCheck(src); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
	for name, c := range map[string][2]string{
		"nobody cancels":         {newCtx + start + `wg.Go(func() { ` + give + ` }); ` + closer + some, "maybe nobody does"},
		"one gives no way out":   {newCtx + `defer cancel(); ` + start + `wg.Go(func() { ` + give + ` }); wg.Go(func() { out <- 1 }); ` + closer + some, "maybe nobody does"},
		"for ever":               {newCtx + `defer cancel(); ` + start + `for range 4 { wg.Go(func() { Spam(ctx, out) }) }; ` + closer + `for range out { }`, "wait for each other"},
		"one is for ever":        {newCtx + `defer cancel(); ` + start + `wg.Go(func() { Give(ctx, out) }); wg.Go(func() { Spam(ctx, out) }); ` + closer + `for range out { }`, "wait for each other"},
		"one waits for the end":  {newCtx + `defer cancel(); ` + start + `wg.Go(func() { Give(ctx, out) }); wg.Go(func() { <-ctx.Done() }); ` + closer + `for range out { }`, "wait for each other"},
		"one sends elsewhere":    {newCtx + `defer cancel(); ` + start + `b := make(chan int); wg.Go(func() { Give(ctx, out) }); wg.Go(func() { Give(ctx, b) }); ` + closer + `for range out { }; close(b)`, "wait for each other|"},
		"another channel":        {newCtx + `defer cancel(); ` + start + `b := make(chan int); wg.Go(func() { Give(ctx, b) }); ` + closer + `for range out { }`, "wait for each other|"},
		"waits before it leaves": {newCtx + start + `wg.Go(func() { Give(ctx, out) }); wg.Wait(); close(out); cancel()`, "wait for each other"},
		"one of every round":     {newCtx + `defer cancel(); all := make(chan int); var wg sync.WaitGroup; for range 3 { out := make(chan int); wg.Go(func() { ` + give + ` }) }; go func() { wg.Wait(); close(all) }(); for range all { }`, "wait for each other|"},
		"the last of every round": {newCtx + `defer cancel(); var wg sync.WaitGroup; for range 3 { x := make(chan int); wg.Go(func() { select { case x <- 1: case <-ctx.Done(): } }) }; ` +
			`out := make(chan int); go func() { wg.Wait(); close(out) }(); for range out { }`, "wait for each other|"},
		"the receiver has a lock": {newCtx + `defer cancel(); m := &Two{n: 0}; ` + start + `wg.Go(func() { m.mu.Lock(); m.mu.Unlock(); Give(ctx, out) }); ` + closer + `m.mu.Lock(); for range out { }; m.mu.Unlock()`, "wait for each other"},
		"one waits for a done":    {newCtx + `defer cancel(); ` + start + `done := make(chan struct{}); wg.Go(func() { Give(ctx, out) }); wg.Go(func() { <-done }); ` + closer + `for range out { }; close(done)`, "wait for each other"},
	} {
		err := goCheck(sharing + "checked func F() { " + c[0] + " }")
		if err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
			continue
		}
		ok := false
		for _, want := range strings.Split(c[1], "|") {
			ok = ok || strings.Contains(err.Error(), want)
		}
		if !ok {
			t.Errorf("%s: want %q, got: %v", name, c[1], err)
		} else {
			t.Logf("refused %s: %v", name, err)
		}
	}
}
