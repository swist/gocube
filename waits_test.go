package main

import (
	"strings"
	"testing"
)

const waiting = `package main
import ("context"; "fmt"; "sync"; "time")
checked func run() error { return nil }
checked func uses(ctx context.Context) { var wg sync.WaitGroup; wg.Wait(); time.Sleep(0); fmt.Println() }
`

// TestWaits is about ordinary Go: timeouts, one answer on a channel, wg.Add and wg.Done.
func TestWaits(t *testing.T) {
	for name, src := range map[string]string{
		"or give up":               `checked func F(c <-chan int) requires ends(c) { select { case <-c: case <-time.After(time.Second): } }`,
		"ctx or give up":           `checked func F(ctx context.Context) error { select { case <-ctx.Done(): return ctx.Err(); case <-time.After(time.Second): return nil } }`,
		"Tick twice":               `checked func F() { t := time.Tick(time.Second); <-t; <-t }`,
		"Tick until ctx ends":      `checked func F(ctx context.Context) requires ends(ctx) { t := time.Tick(time.Second); for { select { case <-ctx.Done(): return; case <-t: } } }`,
		"After ends the loop":      `checked func F(ch chan int) { t := time.After(time.Second); for { select { case <-ch: case <-t: return } } }`,
		"timeout":                  `checked func F() { ctx, cancel := context.WithTimeout(context.Background(), time.Second); defer cancel(); <-ctx.Done() }`,
		"timeout without cancel":   `checked func F() { ctx, cancel := context.WithTimeout(context.Background(), time.Second); <-ctx.Done() }`,
		"done channel":             `checked func F() { done := make(chan bool); go func() { fmt.Println("a"); done <- true }(); <-done }`,
		"one value":                `checked func F() { c := make(chan int); done := make(chan struct{}); go func() { fmt.Println(<-c); close(done) }(); c <- 1; <-done }`,
		"range to the end":         `checked func F() { c := make(chan int); done := make(chan struct{}); go func() { defer close(done); for x := range c { fmt.Println(x) } }(); c <- 1; close(c); <-done }`,
		"Add in the loop":          `checked func F() { var wg sync.WaitGroup; for i := range 3 { wg.Add(1); go func() { defer wg.Done(); fmt.Println(i) }() }; wg.Wait() }`,
		"Add and Done":             `checked func F(n int) { var wg sync.WaitGroup; wg.Add(1); go func() { defer wg.Done(); fmt.Println(n) }(); wg.Wait() }`,
		"Add(len(xs))":             `checked func F(xs []int) requires reads(xs) { var wg sync.WaitGroup; wg.Add(len(xs)); for _, x := range xs { go func() { defer wg.Done(); fmt.Println(x) }() }; wg.Wait() }`,
		"late answer":              `checked func F() { errc := make(chan error, 1); go func() { errc <- nil }(); select { case err := <-errc: fmt.Println(err); case <-time.After(time.Second): fmt.Println("late") } }`,
		"Add(2), two goroutines":   `checked func F(n int) { var wg sync.WaitGroup; wg.Add(2); go func() { defer wg.Done(); fmt.Println(n) }(); go func(x int) { fmt.Println(x); wg.Done() }(n); wg.Wait() }`,
		"Add(n)":                   `checked func F(n int) { var wg sync.WaitGroup; wg.Add(n); for i := 0; i < n; i++ { go func(i int) { defer wg.Done(); fmt.Println(i) }(i) }; wg.Wait() }`,
		"pointer as an argument":   `checked func F() { x := 1; p := &x; var wg sync.WaitGroup; wg.Add(1); go func(p *int) { defer wg.Done(); *p = 2 }(p); wg.Wait(); fmt.Println(x) }`,
		"answer or ctx":            `checked func F(ctx context.Context) error { errc := make(chan error, 1); go func() { errc <- run() }(); select { case err := <-errc: return err; case <-ctx.Done(): return ctx.Err() } }`,
		"one answer on each way":   `checked func F() error { errc := make(chan error, 1); go func() { if err := run(); err != nil { errc <- err; return }; errc <- nil }(); return <-errc }`,
		"answer or close":          `checked func F() error { errc := make(chan error, 1); go func() { defer close(errc); if err := run(); err != nil { errc <- err; return } }(); return <-errc }`,
		"either first":             `checked func F() error { a := make(chan int); b := make(chan int); go func() { a <- 1 }(); go func() { b <- 2 }(); select { case x := <-a: fmt.Println(x); <-b; case y := <-b: fmt.Println(y); <-a }; return nil }`,
		"count to len(xs)":         `checked func F(xs []int) requires reads(xs) { done := make(chan bool); promise owed(done) == len(xs); for i, x := range xs invariant owed(done) == len(xs) - i { go func(y int) { fmt.Println(y); done <- true }(x) }; for i := range xs invariant coming(done) == len(xs) - i { <-done } }`,
		"as much room as promised": `checked func F(xs []int) requires reads(xs) { c := make(chan int, len(xs)); promise owed(c) == len(xs); for i, x := range xs invariant owed(c) == len(xs) - i { c <- x }; close(c); for y := range c { fmt.Println(y) } }`,
		"xs[:n]":                   `checked func F(xs []int, n int) requires reads(xs) && 0 <= n && n <= len(xs) { var wg sync.WaitGroup; wg.Add(n); for _, x := range xs[:n] { go func() { defer wg.Done(); fmt.Println(x) }() }; wg.Wait() }`,
		"room for one a round":     `checked func F(n int) error requires 0 <= n { errc := make(chan error, n); var wg sync.WaitGroup; wg.Add(n); for i := 0; i < n; i++ { go func() { defer wg.Done(); if err := run(); err != nil { errc <- err } }() }; wg.Wait(); select { case err := <-errc: return err; default: }; return nil }`,
		"room for len(xs)":         `checked func F(xs []int) requires reads(xs) { errc := make(chan error, len(xs)); var wg sync.WaitGroup; for range xs { wg.Go(func() { if err := run(); err != nil { errc <- err; return }; fmt.Println() }) }; wg.Wait() }`,
		"stop channel":             `checked func F() { stop := make(chan struct{}); defer close(stop); go func() { <-stop }(); time.Sleep(time.Second) }`,
	} {
		if err := goCheck(waiting + src); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
	for name, c := range map[string]struct{ src, want string }{
		"a new timer each round":                {`checked func F(c <-chan int) { for { select { case <-c: case <-time.After(time.Second): return } } }`, `this loop may never end, because nothing say`},
		"range over Tick":                       {`checked func F() { for range time.Tick(time.Second) { } }`, `this waits for something from result of time`},
		"After twice":                           {`checked func F() { t := time.After(time.Second); <-t; <-t }`, `this waits for something from t, and that ma`},
		"After with default":                    {`checked func F() { t := time.After(time.Second); for { select { case <-t: default: } } }`, `this loop may never end, because nothing say`},
		"nobody sends it":                       {`checked func F() { c := make(chan int); done := make(chan struct{}); go func() { fmt.Println(<-c); close(done) }(); <-done }`, `this waits for something from c, and that ma`},
		"Add(2), one goroutine":                 {`checked func F(n int) { var wg sync.WaitGroup; wg.Add(2); go func() { defer wg.Done(); fmt.Println(n) }(); wg.Wait() }`, `Add only works if it's clear that the number`},
		"Add(n), one is skipped":                {`checked func F(n int) { var wg sync.WaitGroup; wg.Add(n); for i := 0; i < n; i++ { if i == 2 { continue }; go func(i int) { defer wg.Done(); fmt.Println(i) }(i) }; wg.Wait() }`, `Add only works if it's clear that the number`},
		"pointer as an argument, read too soon": {`checked func F() { x := 1; p := &x; var wg sync.WaitGroup; wg.Add(1); go func(p *int) { defer wg.Done(); *p = 2 }(p); fmt.Println(x); wg.Wait() }`, `can't prove that x may be read here`},
		"Add(n), a func changes n":              {`checked func F() { n := 1; more := func() { n = 5 }; var wg sync.WaitGroup; wg.Add(n); more(); for i := 0; i < n; i++ { go func() { defer wg.Done() }() }; wg.Wait() }`, `Add only works if it's clear that the number`},
		"Add(n), a pointer changes n":           {`checked func F() { n := 1; p := &n; var wg sync.WaitGroup; wg.Add(n); *p = 5; for i := 0; i < n; i++ { go func() { defer wg.Done() }() }; wg.Wait() }`, `Add only works if it's clear that the number`},
		"Add(n), xs[:m]":                        {`checked func F(xs []int, n, m int) requires reads(xs) && 0 <= m && m <= len(xs) { var wg sync.WaitGroup; wg.Add(n); for range xs[:m] { go func() { defer wg.Done() }() }; wg.Wait() }`, `Add only works if it's clear that the number`},
		"Add(n), xs[1:n]":                       {`checked func F(xs []int, n int) requires reads(xs) && 1 <= n && n <= len(xs) { var wg sync.WaitGroup; wg.Add(n); for range xs[1:n] { go func() { defer wg.Done() }() }; wg.Wait() }`, `Add only works if it's clear that the number`},
		"room for one, two a round":             {`checked func F(n int) requires 0 <= n { errc := make(chan error, n); var wg sync.WaitGroup; for i := 0; i < n; i++ { wg.Go(func() { errc <- run(); errc <- run() }) }; wg.Wait() }`, `possible deadlock`},
		"room for each, and one more":           {`checked func F(n int) requires 0 <= n { errc := make(chan error, n); var wg sync.WaitGroup; for i := 0; i < n; i++ { wg.Go(func() { errc <- run() }) }; errc <- run(); wg.Wait() }`, `possible deadlock`},
		"room for n, n changes":                 {`checked func F(n int) requires 0 <= n && n < 100 { errc := make(chan error, n); var wg sync.WaitGroup; n++; for i := 0; i < n; i++ { wg.Go(func() { errc <- run() }) }; wg.Wait() }`, `possible deadlock`},
		"room for n, a func changes n":          {`checked func F() { n := 1; more := func() { n = 5 }; errc := make(chan error, n); var wg sync.WaitGroup; more(); for i := 0; i < n; i++ { wg.Go(func() { errc <- run() }) }; wg.Wait() }`, `possible deadlock`},
		"Add(n), n changes":                     {`checked func F(n int) { n++; var wg sync.WaitGroup; wg.Add(n); n++; for i := 0; i < n; i++ { go func(i int) { defer wg.Done(); fmt.Println(i) }(i) }; wg.Wait() }`, `Add only works if it's clear that the number`},
		"answer or ctx, no room":                {`checked func F(ctx context.Context) error { errc := make(chan error); go func() { errc <- run() }(); select { case err := <-errc: return err; case <-ctx.Done(): return ctx.Err() } }`, `this waits until somebody receives from errc`},
		"no answer on one way":                  {`checked func F() error { errc := make(chan error, 1); go func() { if err := run(); err != nil { errc <- err; return } }(); return <-errc }`, `this waits for something from errc, and that`},
		"alone":                                 {`checked func F() { a := make(chan int); a <- 1; <-a }`, `these can all wait for each other`},
		"other order":                           {`checked func F() { a := make(chan int); b := make(chan int); go func() { a <- 1; b <- 1 }(); <-b; <-a }`, `these can all wait for each other`},
		"two sends, room for one":               {`checked func F() { c := make(chan int, 1); f := func() { c <- 1 }; f(); f() }`, `this waits until somebody receives from c, a`},
		"many sends, room for one":              {`checked func F(xs []int) requires reads(xs) { c := make(chan int, 1); for _, x := range xs { go func(y int) { c <- y }(x) } }`, `this waits until somebody receives from c, a`},
		"waits for its own group":               {`checked func F() { b := make(chan int); var wg sync.WaitGroup; wg.Go(func() { go func() { wg.Wait(); close(b) }() }); wg.Go(func() { for range b { } }); wg.Wait() }`, `a goroutine can only Wait for the WaitGroup`},
		"a goroutine that stays": {`checked func Consume(in <-chan int) { for range in { } }
checked func Consumer(in <-chan int) { go Consume(in) }
checked func F() { a, b := make(chan int), make(chan int); go func() { Consumer(b); for range a { } }(); a <- 1; close(a) }`, ``},
	} {
		if err := goCheck(waiting + c.src); err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		}
	}
}
