package main

import (
	"fmt"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

var hanging = counting + `checked func Consume(in <-chan int) { for range in { } }
checked func Consumer(in <-chan int) { go Consume(in) }
checked func Double(in <-chan int) <-chan int { out := make(chan int); go func() { defer close(out); for x := range in { out <- x + x } }(); return out }
checked func Upto(n int) <-chan int { out := make(chan int); go func() { defer close(out); for i := range n { out <- i } }(); return out }
checked func First(in <-chan int) int { return <-in }
pure type Left struct { mu sync.Mutex; N int }
pure type Right struct { mu sync.Mutex; N int }
checked func LockLeft(l *Left) requires shared(l) { l.mu.Lock(); l.mu.Unlock() }
pure type Reader struct { log *Left; Pos int } requires shared(log)
pure type Ask struct { N int; Reply chan<- int } requires owns(Reply) && owed(Reply) == 1
checked func Answer(in <-chan *Ask) { for q := range in { q.Reply <- q.N; close(q.Reply) } }
`

const group = "var wg sync.WaitGroup; "

func TestNoHangs(t *testing.T) {
	for name, src := range map[string]string{
		"a generator":           `checked func F(n int) int { sum := 0; for x := range Upto(n) { sum += x }; return sum }`,
		"a pipeline":            `checked func F(n int) int { sum := 0; for x := range Double(Double(Upto(n))) { sum += x }; return sum }`,
		"consume in a call":     `checked func F(n int) { Consume(Upto(n)) }`,
		"consume in go":         `checked func F(n int) { go Consume(Upto(n)) }`,
		"consume in both":       `checked func F(n int) { Consumer(Double(Upto(n))) }`,
		"room for all":          `checked func F() { ch := make(chan int, 2); promise owed(ch) == 2; ch <- 1; ch <- 2 }`,
		"room, never received":  `checked func F() { ch := make(chan int, 1); promise owed(ch) == 1; go func() { ch <- 1 }() }`,
		"one result":            `checked func F() int { ch := make(chan int); promise owed(ch) == 1; go func() { ch <- 1 }(); return <-ch }`,
		"done":                  `checked func F() { done := make(chan struct{}); go func() { close(done) }(); <-done }`,
		"done, by defer":        `checked func F(p *Account) requires owns(p) { done := make(chan struct{}); go func() { defer close(done); p.Balance = 1 }(); <-done }`,
		"workers":               `checked func F(n int) { ch := make(chan int); ` + group + `for range 3 { wg.Go(func() { for range ch { } }) }; for i := range n { ch <- i }; close(ch); wg.Wait() }`,
		"workers, some":         `checked func F(n, k int) requires 1 <= k { ch := make(chan int); ` + group + `for range k { wg.Go(func() { for range ch { } }) }; for i := range n { ch <- i }; close(ch); wg.Wait() }`,
		"wait and close":        `checked func F(n int) { ch := make(chan int); ` + group + `for range n { wg.Go(func() { ch <- 1 }) }; go func() { wg.Wait(); close(ch) }(); for range ch { } }`,
		"fan in":                `checked func F(a, b <-chan int) <-chan int { out := make(chan int); ` + group + `wg.Go(func() { for x := range a { out <- x } }); wg.Go(func() { for x := range b { out <- x } }); go func() { wg.Wait(); close(out) }(); return out }`,
		"lock while receiving":  `checked func F(c *Counter, n int) requires shared(c) { for range Upto(n) { x := Get(c) } }`,
		"one order":             `checked func F(l *Left, r *Right) requires shared(l) && shared(r) { l.mu.Lock(); r.mu.Lock(); r.mu.Unlock(); l.mu.Unlock() }; checked func G(l *Left, r *Right) requires shared(l) && shared(r) { l.mu.Lock(); defer l.mu.Unlock(); r.mu.Lock(); r.mu.Unlock() }`,
		"one by one":            `checked func F(a, b *Left) requires shared(a) && shared(b) { LockLeft(a); LockLeft(b) }`,
		"select on either":      `checked func F(n int) int { done := make(chan struct{}); go func() { close(done) }(); in := Upto(n); x := 0; select { case x = <-in: case <-done: }; for range in { }; return x }`,
		"select with default":   `checked func F(ch chan int) requires sends(ch) { select { case ch <- 1: default: } }`,
		"the second case":       "trusted type context.Context\ntrusted func (ctx context.Context) Done() <-chan struct{}\nchecked func F(ctx context.Context, n int) { in := Upto(n); select { case <-ctx.Done(): case <-in: }; for range in { } }",
		"arrives":               "trusted func after(n int) <-chan int\n\tensures arrives(result)\nchecked func F() int { return <-after(3) }",
		"a reply":               `checked func F(qs chan<- *Ask) int requires sends(qs) { re := make(chan int, 1); promise owed(re) == 1; qs <- &Ask{N: 1, Reply: re}; return <-re }`,
		"a server":              `checked func F() int { qs := make(chan *Ask); go Answer(qs); re := make(chan int, 1); promise owed(re) == 1; qs <- &Ask{N: 1, Reply: re}; close(qs); return <-re }`,
		"recursion":             `checked func F(in <-chan int, n int) { if n > 0 { F(in, n-1); return }; for range in { } }`,
		"through a second name": `checked func F(n int) { a := Upto(n); b := a; for range b { } }`,
		"not used":              `checked func F() { ch := make(chan int) }`,
		"closed, not received":  `checked func F() { ch := make(chan int); close(ch) }`,
		"in a loop":             `checked func F(n int) { for i := range n { for range Upto(i) { } } }`,
		"for others":            `checked func F(in <-chan int, out chan<- int) requires sends(out) { x := <-in; out <- x }`,
		"a field and a param":   `checked func F(a *Ask, in <-chan int) requires owns(a) { a.Reply <- 1; close(a.Reply); for range in { } }`,
		"break out of endless":  `checked func (s *Reader) Err() int requires reads(s) { return s.Pos }; checked func F(s *Reader) int requires owns(s) { for decreases s.Pos { if s.Pos < 7 { break }; s.Pos-- }; return s.Err() }`,
	} {
		full := hanging + src
		if name == "arrives" {
			full += "\nfunc after(n int) <-chan int { return nil }"
		}
		if name == "the second case" {
			full = strings.Replace(full, `import "sync"`, "import (\"sync\"; \"context\")", 1)
		}
		if err := goCheck(full); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestHangsReject(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		// Nobody is there
		"never closed":           {`checked func F() { ch := make(chan int); go func() { ch <- 1 }(); for range ch { break }; <-ch }`, "maybe nobody does|may never come"},
		"range, never closed":    {`checked func F(n int) { ch := make(chan int); ` + group + `for range n { wg.Go(func() { ch <- 1 }) }; go func() { wg.Wait() }(); for range ch { } }`, "never ends|without close(ch)"},
		"nobody receives":        {`checked func F() { ch := make(chan int); ch <- 1 }`, "maybe nobody does"},
		"nobody receives, go":    {`checked func F() { ch := make(chan int); go func() { ch <- 1 }() }`, "maybe nobody does"},
		"stops early":            {`checked func F(n int) int { for x := range Upto(n) { if x > 3 { return x } }; return 0 }`, "maybe nobody does"},
		"receives one":           {`checked func F(n int) int { return First(Upto(n)) }`, "maybe nobody does"},
		"dropped":                {`checked func F(n int) { x := Upto(n) }`, "maybe nobody does"},
		"dropped in a loop":      {`checked func F(n int) { for i := range n { x := Upto(i) } }`, "maybe nobody does"},
		"maybe no workers":       {`checked func F(n, k int) { ch := make(chan int); ` + group + `for range k { wg.Go(func() { for range ch { } }) }; for i := range n { ch <- i }; close(ch); wg.Wait() }`, "maybe none is"},
		"a worker that stops":    {`checked func F(n int) { ch := make(chan int); go func() { for x := range ch { if x > 3 { return } } }(); for i := range n { ch <- i }; close(ch) }`, "maybe nobody does"},
		"too little room":        {`checked func F() { ch := make(chan int, 1); promise owed(ch) == 2; ch <- 1; ch <- 2 }`, "maybe nobody does"},
		"more than promised":     {`checked func F() { ch := make(chan int, 1); promise owed(ch) == 1; ch <- 1; ch <- 2 }`, "exactly as many"},
		"fewer than promised":    {`checked func F(b bool) int { ch := make(chan int); promise owed(ch) == 1; go func() { if b { ch <- 1 } }(); return <-ch }`, "exactly as many"},
		"closed in one branch":   {`checked func F(b bool) { ch := make(chan int); go func() { if b { close(ch) } }(); <-ch }`, "without close(ch)"},
		"closed after for ever":  {`checked func F() { ch := make(chan int); go func() { for { }; close(ch) }(); <-ch }`, "may never end"},
		"select on nothing":      {`checked func F() { select { } }`, "may never come"},
		"nil":                    {`checked func F() { var ch <-chan int; <-ch }`, "may never come"},
		"trusted":                {"trusted func after(n int) <-chan int\nchecked func F() int { return <-after(3) }", "arrives(result)"},
		"one of a slice":         {`checked func F(chs []chan int) requires 1 <= len(chs) { <-chs[0] }`, "may never come"},
		"put in a struct":        {`checked func F() { ch := make(chan int); t := &Topic{subs: ch}; <-ch }`, "may never come"},
		"no reply":               {`checked func F(in <-chan *Req) { for r := range in { } }; checked func G(in chan<- *Req) requires sends(in) { re := make(chan int); in <- &Req{N: 1, Reply: re}; for range re { } }`, "without close"},
		"others were received":   {`checked func F() { ` + group + `for range 3 { q := 1; x := make(chan int); wg.Go(func() { for range x { } }); close(x) }; ch := make(chan int); go func() { ch <- 1 }(); wg.Wait() }`, "maybe nobody does"},
		"one more than promised": {`checked func F() { ch := make(chan int, 1); promise owed(ch) == 1; ch <- 1; <-ch; <-ch }`, "without close"},

		// In a circle
		"wait first":            {`checked func F() { ch := make(chan int); ` + group + `wg.Go(func() { ch <- 1 }); wg.Wait(); close(ch); for range ch { } }`, "wait for each other"},
		"send first":            {`checked func F(n int) { ch := make(chan int); for i := range n { ch <- i }; close(ch); for range ch { } }`, "wait for each other"},
		"all in, then out":      {`checked func F(n int) { todo := make(chan int); out := Double(todo); for i := range n { todo <- i }; close(todo); for range out { } }`, "wait for each other"},
		"send first, in a call": {`checked func Send(out chan<- int) requires owns(out) { defer close(out); out <- 1 }; checked func F() { ch := make(chan int); Send(ch); for range ch { } }`, "wait for each other"},
		"send, then return it":  {`checked func Send(out chan<- int) requires owns(out) { defer close(out); out <- 1 }; checked func Sent() <-chan int { ch := make(chan int); Send(ch); return ch }; checked func F() { for range Sent() { } }`, "wait for each other"},
		"send from a struct":    {`checked func Send(a *Ask) requires owns(a) { a.Reply <- 1; close(a.Reply) }; checked func F() int { re := make(chan int); promise owed(re) == 1; a := &Ask{N: 1, Reply: re}; Send(a); return <-re }`, "maybe nobody does|each other"},
		"wait for last round":   {`checked func F() { var wg sync.WaitGroup; for range 2 { wg.Wait(); wg.Go(func() { }) }; wg.Wait() }`, "started before it"},
		"lend it to a sender":   {`checked func Send(out chan<- int) requires sends(out) { out <- 1 }; checked func F() { ch := make(chan int); Send(ch); close(ch); for range ch { } }`, "wait for each other"},
		"no go around wait":     {`checked func F(n int) { ch := make(chan int); ` + group + `for range n { wg.Go(func() { ch <- 1 }) }; wg.Wait(); close(ch); for range ch { } }`, "wait for each other"},
		"each for the other":    {`checked func F() { a := make(chan int); b := make(chan int); go func() { <-a; close(b) }(); <-b; close(a) }`, "wait for each other"},
		"two locks":             {`checked func F(l *Left, r *Right) requires shared(l) && shared(r) { l.mu.Lock(); r.mu.Lock(); r.mu.Unlock(); l.mu.Unlock() }; checked func G(l *Left, r *Right) requires shared(l) && shared(r) { r.mu.Lock(); l.mu.Lock(); l.mu.Unlock(); r.mu.Unlock() }`, "same order"},
		"two locks, in a call":  {`checked func F(l *Left, r *Right) requires shared(l) && shared(r) { l.mu.Lock(); r.mu.Lock(); r.mu.Unlock(); l.mu.Unlock() }; checked func G(l *Left, r *Right) requires shared(l) && shared(r) { r.mu.Lock(); LockLeft(l); r.mu.Unlock() }`, "same order"},
		"the same type":         {`checked func F(a, b *Left) requires shared(a) && shared(b) { a.mu.Lock(); b.mu.Lock(); b.mu.Unlock(); a.mu.Unlock() }`, "other way around"},
		"send with a lock":      {`checked func F(l *Left) requires shared(l) { ch := make(chan int); go func() { for range ch { LockLeft(l) } }(); l.mu.Lock(); ch <- 1; l.mu.Unlock(); close(ch) }`, "wait for each other"},
		"receive with a lock":   {`checked func F(l *Left) requires shared(l) { ch := make(chan int); go func() { l.mu.Lock(); l.mu.Unlock(); close(ch) }(); l.mu.Lock(); <-ch; l.mu.Unlock() }`, "wait for each other"},
		"wait with a lock":      {`checked func Tell(l *Left, ch chan int) requires shared(l) && owns(ch) { LockLeft(l); close(ch) }; checked func F(l *Left) requires shared(l) { ch := make(chan int); go Tell(l, ch); l.mu.Lock(); <-ch; l.mu.Unlock() }`, "wait for each other"},
		"a group for a channel": {`checked func F() { a := make(chan int); ` + group + `wg.Go(func() { <-a }); wg.Wait(); close(a) }`, "wait for each other"},
		"in a call":             {`checked func Both(a, b <-chan int) { for range a { }; for range b { } }; checked func F() { a := make(chan int); b := make(chan int); go func() { b <- 1; close(b); a <- 1; close(a) }(); Both(a, b) }`, "wait for each other"},
		"across a result":       {`checked func Late(in <-chan int) <-chan int { out := make(chan int); go func() { for range in { }; close(out) }(); return out }; checked func F() { a := make(chan int); b := Late(a); <-b; close(a) }`, "wait for each other"},
		"reply without room":    {`checked func F(b bool) { ch := make(chan int); ch <- 1; if b { for range ch { } }; close(ch) }`, "never ends|each other|maybe nobody"},
	} {
		err := goCheck(hanging + c.src)
		if err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
			continue
		}
		ok := false
		for _, w := range strings.Split(c.want, "|") {
			ok = ok || strings.Contains(err.Error(), w)
		}
		if !ok {
			t.Errorf("%s: %v", name, err)
		} else {
			t.Logf("refused %s: %v", name, err)
		}
	}
}

// hangsToo is for tests about something else: whether this is one of the programs in list,
// which are fine apart from maybe waiting for ever.
func hangsToo(t *testing.T, src, name string, list ...string) bool {
	if !slices.Contains(list, name) {
		return false
	}
	if err := goCheck(src); err == nil || !strings.Contains(err.Error(), "possible deadlock") && !strings.Contains(err.Error(), "this loop may never end") {
		t.Errorf("%s: may hang, but: %v", name, err)
	}
	mayHang(t)
	if err := goCheck(src); err != nil && !unused(err) {
		t.Errorf("%s: %v", name, err)
	}
	allowHangs = false
	return true
}

// neverEnds is for tests about what else is wrong with src, if it's one of those in list:
// they have a loop that never ends. Call what it gives after the test.
func neverEnds(t *testing.T, src, name string, list ...string) func() {
	if !slices.Contains(list, name) {
		return func() {}
	}
	if err := goCheck(src); err == nil || !strings.Contains(err.Error(), "this loop may never end") {
		t.Errorf("%s: never ends, but: %v", name, err)
	}
	allowHangs = true
	return func() { allowHangs = false }
}

// mayHang lets the checker accept programs that hang, until the test ends.
func mayHang(t *testing.T) {
	allowHangs = true
	t.Cleanup(func() { allowHangs = false })
}

// node is a statement, or several with something around them.
type node struct {
	text  string // with a % for what is inside
	block bool
	in    []*node
}

func (n *node) String() string {
	if !n.block {
		return n.text
	}
	inner := ""
	for _, x := range n.in {
		inner += x.String() + "; "
	}
	return strings.Replace(n.text, "%", inner, 1)
}

func (n *node) copy() *node {
	out := &node{n.text, n.block, nil}
	for _, x := range n.in {
		out.in = append(out.in, x.copy())
	}
	return out
}

func (n *node) blocks() (out []*node) {
	if n.block {
		out = append(out, n)
	}
	for _, x := range n.in {
		out = append(out, x.blocks()...)
	}
	return out
}

func one(text string) *node                 { return &node{text: text} }
func around(text string, in ...*node) *node { return &node{text, true, in} }

// change makes a small change somewhere.
func (n *node) change(r *rand.Rand, more bool) {
	blocks := n.blocks()
	b := blocks[r.IntN(len(blocks))]
	if len(b.in) == 0 {
		return
	}
	i := r.IntN(len(b.in))
	x := b.in[i]
	without := func() { b.in = append(b.in[:i:i], b.in[i+1:]...) }
	put := func(x *node) {
		to := blocks[r.IntN(len(blocks))]
		k := r.IntN(len(to.in) + 1)
		to.in = append(to.in[:k:k], append([]*node{x}, to.in[k:]...)...)
	}
	inside := func(k *node) bool { return slices.ContainsFunc(x.blocks(), func(o *node) bool { return o == k }) }
	switch r.IntN(map[bool]int{false: 13, true: 17}[more]) {
	case 13, 14, 15, 16: // with q, on which one value is promised, and d, which can only be closed
		put(one(oneOf(r, "q <- 1", "<-q", "go func() { <-a; q <- 1 }()", "go func() { <-b; close(d) }()", "for { select { case b <- 1: case <-q: return } }", "for { select { case a <- 1: case <-q: break } }", "close(d)", "<-d", "for { select { case a <- 1: case <-d: return } }",
			"UntilQuit(a, q)", "UntilQuit(b, q)", "go UntilQuit(a, q)", "go func() { for range 2 { <-a }; q <- 1 }()", "wg.Go(func() { <-a; <-a; close(d) })", "for { select { case x := <-a: b <- x; case <-q: return; default: pause() } }",
			"{ e := make(chan int, 1); go func() { e <- 1 }(); select { case <-e: case <-a: } }", "{ e := make(chan int); go func() { if yes() { e <- 1; return }; e <- 2 }(); <-e }", "{ e := make(chan int, 1); go func() { defer close(e); if yes() { e <- 1 } }(); if yes() { <-e } }",
			"{ e := make(chan int); go func() { <-e; q <- 1 }(); e <- 1 }", "{ e := make(chan int); go func() { e <- 1; e <- 1 }(); <-e; if yes() { <-e } }", "{ e := make(chan int, 1); if yes() { e <- 1 } else { <-a; e <- 2 }; <-e }", "{ e := make(chan int); go func() { e <- 1 }(); go func() { e <- 1 }(); <-e; <-b; <-e }",
			"wg.Add(1); go func() { defer wg.Done(); <-a }()", "wg.Add(2); go func() { defer wg.Done(); <-d }(); go func(x int) { b <- x; wg.Done() }(1)", "wg.Add(2); for range 2 { go func() { defer wg.Done(); if yes() { return }; <-a }() }", "{ t := After(); select { case <-t: case <-a: } }", "{ t := After(); for { select { case a <- 1: case <-t: return } } }", "{ t := After(); <-t; if yes() { <-d } }",
			"for range 2 { e := make(chan int); f := make(chan int); go func() { <-e; f <- 1 }(); if yes() { e <- 1 }; <-f }", "for range 2 { e := make(chan int); go func() { <-a; e <- 1 }(); a <- 1; <-e }")))
	case 11, 12: // senders that share a WaitGroup, and give up when a context ends
		put(one(oneOf(r, "wg.Go(func() { Give(ctx, a) })", "wg.Go(func() { Give(ctx2, b) })", "for range 2 { wg.Go(func() { Give(ctx, b) }) }", "wg.Go(func() { GiveAll(ctx, a, b) })", "wg.Go(func() { Spam(ctx, b) })", "wg.Go(func() { Spam(ctx2, a) })", "wg.Go(func() { select { case b <- 1: case <-ctx.Done(): } })",
			"wg.Go(func() { select { case a <- 1: case b <- 1: case <-ctx.Done(): } })", "go func() { wg.Wait(); close(b) }()", "go func() { wg.Wait(); close(a) }()", "wg.Wait(); close(b)", "for range b { if yes() { break } }", "for range a { if yes() { return } }", "for range b { if yes() { cancel(); return } }",
			"for range 2 { x := make(chan int); wg.Go(func() { Give(ctx, x) }); if yes() { <-x } }", "{ var g sync.WaitGroup; x := make(chan int); g.Go(func() { Give(ctx, x) }); wg.Go(func() { Give(ctx, b) }); go func() { g.Wait(); close(x) }(); for range x { if yes() { break } } }", "for range Merge(ctx, a) { if yes() { break } }", "for range Merge(ctx2, a) { }",
			"if yes() { wg.Go(func() { Give(ctx, b) }) }", "wg.Go(func() { <-ctx.Done() })", "for range 2 { if yes() { wg.Wait() }; x := make(chan int); wg.Go(func() { Give(ctx, x) }); <-x }")))
	case 9, 10:
		put(one(oneOf(r, "cancel()", "stop()", "defer cancel()", "defer stop()", "if yes() { cancel() }", "<-ctx.Done()", "<-ctx2.Done()", "Watch(ctx)", "go Watch(ctx2)", "Watch(ctx2)", "Later(cancel)", "go Later(stop)", "go Later(cancel)",
			"Feed(ctx, a)", "go Feed(ctx2, b)", "select { case a <- 1: case <-ctx.Done(): }", "select { case <-a: case <-ctx2.Done(): }", "{ w := &Watcher{ctx, 0}; w.Run() }", "{ w := &Watcher{ctx2, 0}; go w.Run() }", "{ w := &Watcher{ctx2, 0}; w.ctx = ctx; go w.Run() }",
			"{ j := &Job{ctx, cancel}; StopJob(j) }", "{ j := &Job{ctx2, stop}; go StopJob(j) }", "{ child, end := context.WithCancel(ctx2); go Watch(child); go Later(end) }", "{ child, end := context.WithCancel(ctx); go Watch(child); if yes() { end() } }", "for { select { case <-ctx.Done(): return; case x := <-a: b <- x } }", "for i := range 3 { if i == 1 { cancel(); break } }",
			"cancel(); return", "{ child := Derived(ctx); go Watch(child) }", "for until ended(ctx) { if err := ctx.Err(); err != nil { break }; if yes() { cancel() }; pause() }", "for { x, ok := <-a; if !ok || x > 0 { stop(); break } }")))
	case 0:
		without()
	case 1, 2: // move
		without()
		blocks = slices.DeleteFunc(blocks, inside)
		put(x)
	case 3:
		put(x.copy())
	case 4:
		b.in[i] = around("if yes() { % }", x)
	case 5:
		b.in[i] = around("go func() { % }()", x)
	case 6:
		if x.block { // take away what is around it
			b.in = append(b.in[:i:i], append(slices.Clone(x.in), b.in[i+1:]...)...)
		}
	case 7:
		b.in[i] = around(oneOf(r, "for range 2 { % }", "wg.Go(func() { % })", "for range some() { % }"), x)
	case 8:
		put(one(oneOf(r, "a <- 1", "<-a", "b <- 1", "<-b", "<-c", "c <- 1", "close(a)", "close(b)", "for range a { }", "for range b { }", "wg.Wait()", "Consume(a)", "Consumer(b)", "LockLeft(l)", "return",
			"l.mu.Lock()", "l.mu.Unlock()", "m.mu.Lock()", "m.mu.Unlock()", "select { case <-a: case <-b: }", "select { case a <- 1: case <-b: }", "select { case b <- 1: default: }", "a <- <-b", "for range Double(a) { }", "for x := range a { b <- x }", "Fill(a)", "Fill(b)", "FillAndClose(a)", "go FillAndClose(a)", "go FillAndClose(b)", "{ x := &Box{Out: a}; FillBox(x) }", "{ x := &Box{Out: b}; go FillBox(x) }",
			"Poll(a)", "go Poll(b)", "Quit(a, b)", "go Quit(a, b)", "Quit(b, a)", "for { select { case _, ok := <-a: if !ok { return }; default: pause() } }", "for { select { case <-b: return; case x := <-a: l.mu.Lock(); l.N = x; l.mu.Unlock() } }", "for { x, ok := <-a; if !ok { break }; b <- x }")))
	}
}

func oneOf(r *rand.Rand, from ...string) string { return from[r.IntN(len(from))] }

// quitShapes are more of those, with a channel that tells somebody to stop.
func quitShapes() []*node {
	run := func(in ...*node) *node { return around("go func() { % }()", in...) }
	three := around("for range 3 { % }", one("<-a"))
	return []*node{
		around("%", run(three, one("q <- 1")), one("for { select { case a <- 1: case <-q: return } }")),
		around("%", run(three, one("close(d)")), one("for { select { case a <- 1: case <-d: return } }")),
		around("%", run(three, one("q <- 1")), one("UntilQuit(a, q)")),
		around("%", one("go UntilQuit(a, q)"), three, one("q <- 1")),
		around("%", run(one("<-a"), one("close(d)")), one("a <- 1"), one("<-d")),
		around("%", run(one("<-a"), one("<-b"), one("q <- 1")), one("a <- 1"), one("b <- 1"), one("<-q")),
		around("%", around("for range 2 { % }", one("wg.Add(1); go func() { defer wg.Done(); b <- 1 }()")), run(one("wg.Wait()"), one("close(d)")), one("<-b"), one("<-b"), one("<-d")),
		around("%", run(around("for { select { case <-d: return; case <-a: % } }")), one("a <- 1"), one("close(d)")),
	}
}

// hangShapes are programs that end, to begin with.
func hangShapes() []*node {
	send := func(ch string) *node { return around("for range 3 { % }", one(ch+" <- 1")) }
	drain := func(ch string, in ...*node) *node { return around("for range "+ch+" { % }", in...) }
	run := func(in ...*node) *node { return around("go func() { % }()", in...) }
	wait := func(in ...*node) *node { return around("wg.Go(func() { % })", in...) }
	lock := func(l string, in ...*node) *node {
		return around("%", append(append([]*node{one(l + ".mu.Lock()")}, in...), one(l+".mu.Unlock()"))...)
	}
	return []*node{
		around("%", run(send("a"), one("close(a)")), drain("a")),
		around("%", run(send("a"), one("close(a)")), run(drain("a", one("b <- 1")), one("close(b)")), drain("b")),
		around("%", around("for range 2 { % }", wait(drain("a", one("b <- 1")))), run(send("a"), one("close(a)")), run(one("wg.Wait()"), one("close(b)")), drain("b")),
		around("%", wait(drain("a")), send("a"), one("close(a)"), one("wg.Wait()"), one("close(b)")),
		around("%", run(one("close(a)")), one("<-a"), run(one("<-a"), one("close(b)")), one("<-b")),
		around("%", run(one("c <- 1"), one("c <- 1")), one("<-c"), one("<-c")),
		around("%", wait(one("c <- 1")), wait(one("c <- 1")), one("wg.Wait()"), one("<-c")),
		around("%", wait(lock("l", lock("m"))), wait(lock("l"), lock("m")), lock("l"), one("wg.Wait()"), lock("m")),
		around("%", run(lock("l"), one("close(a)")), one("<-a"), lock("l", lock("m"))),
		around("%", run(send("a"), one("close(a)")), drain("a", lock("m"))),
		around("%", wait(send("a")), wait(send("b")), run(drain("a")), run(drain("b")), one("wg.Wait()"), one("close(a)"), one("close(b)")),
		around("%", run(send("a"), one("close(a)")), run(one("close(b)")), one("select { case <-a: case <-b: }"), drain("a")),
		around("%", run(drain("Double(a)")), send("a"), one("close(a)")),
		around("%", one("Consumer(a)"), send("a"), one("close(a)")),
		around("%", wait(one("Poll(a)")), send("a"), one("close(a)"), one("wg.Wait()")),
		around("%", wait(one("Quit(a, b)")), send("a"), one("close(b)"), one("wg.Wait()")),
		around("%", run(send("a"), one("close(b)")), one("for { select { case <-b: return; case x := <-a: l.mu.Lock(); l.N = x; l.mu.Unlock() } }")),
		around("%", one("go FillAndClose(a)"), drain("a")),
		around("%", run(one("{ x := &Box{Out: a}; FillBox(x) }")), drain("a")),
		around("%", run(one("Fill(a)"), one("FillAndClose(a)")), run(drain("a", one("b <- 1")), one("close(b)")), drain("b")),
		around("%", one("defer cancel()"), run(one("Watch(ctx)")), one("pause()")),
		around("%", wait(one("Watch(ctx2)")), wait(one("Watch(ctx)")), one("cancel()"), one("wg.Wait()")),
		around("%", one("defer cancel()"), one("go Feed(ctx, a)"), one("<-a")),
		around("%", one("go Feed(ctx2, a)"), run(drain("a", one("select { case b <- 1: case <-ctx.Done(): }")), one("close(b)")), one("<-b"), one("cancel()")),
		around("%", run(one("Later(stop)")), one("<-ctx2.Done()"), one("cancel()"), one("<-ctx.Done()")),
		around("%", one("{ w := &Watcher{ctx, 0}; go w.Run() }"), one("{ j := &Job{ctx, cancel}; StopJob(j) }")),
		around("%", wait(one("<-ctx.Done()"), one("stop()")), one("go Watch(ctx2)"), run(send("a"), one("close(a)")), drain("a"), one("cancel()"), one("wg.Wait()")),
		around("%", around("for range 2 { % }", wait(one("Watch(ctx)"), one("cancel()"))), one("cancel()"), one("wg.Wait()")),
		around("%", wait(one("Fill(a)")), wait(one("Fill(a)")), run(one("wg.Wait()"), one("close(a)")), drain("a")),
		around("%", one("defer cancel()"), around("for range 3 { % }", wait(one("Give(ctx, b)"))), run(one("wg.Wait()"), one("close(b)")), drain("b", one("if yes() { return }"))),
		around("%", one("defer cancel()"), one("go Feed(ctx, a)"), wait(one("GiveAll(ctx, a, b)")), wait(one("select { case b <- 1: case <-ctx.Done(): }")), run(one("wg.Wait()"), one("close(b)")), drain("b", one("if yes() { return }"))),
		around("%", one("defer cancel()"), wait(one("Spam(ctx, a)")), wait(one("Spam(ctx, a)")), run(one("wg.Wait()"), one("close(a)")), one("<-a")),
		around("%", one("defer cancel()"), run(send("a"), one("close(a)")), wait(drain("a", one("Give(ctx, b)"))), run(one("wg.Wait()"), one("close(b)")), drain("b", one("if yes() { return }"))),
	}
}

// TestHangsRandom changes programs that end in small ways, a few times each. Go runs those
// that the checker still accepts, and all their goroutines have to end. It also runs some
// that were refused, to see how many of those would have been fine.
func TestHangsRandom(t *testing.T) {
	programs, seed := 800, 1
	fmt.Sscan(os.Getenv("PROGRAMS"), &programs)
	fmt.Sscan(os.Getenv("SEED"), &seed)
	const header = `package main
import ("sync"; "context")
trusted type context.Context
trusted type context.CancelFunc
trusted func context.Background() context.Context
trusted func context.WithCancel(parent context.Context) (ctx context.Context, cancel context.CancelFunc) ensures owns(cancel) && (!ends(cancel) || ends(ctx)) && (!ends(parent) || ends(ctx))
trusted func (ctx context.Context) Err() error ensures err != nil || !ended(ctx)
trusted pure func (ctx context.Context) Done() <-chan struct{} ensures !ends(ctx) || ends(result)
trusted func Derived(ctx context.Context) context.Context ensures !ends(ctx) || ends(result)
checked func Watch(ctx context.Context) { for until ended(ctx) { if err := ctx.Err(); err != nil { return }; pause() } }
checked func Later(f context.CancelFunc) requires owns(f) { pause(); f() }
checked func Give(ctx context.Context, out chan<- int) requires sends(out) { select { case out <- 1: case <-ctx.Done(): } }
checked func GiveAll(ctx context.Context, in <-chan int, out chan<- int) requires sends(out) { for x := range in { select { case out <- x: case <-ctx.Done(): return } } }
checked func Spam(ctx context.Context, out chan<- int) requires sends(out) { for { select { case out <- 1: case <-ctx.Done(): return } } }
checked func Merge(ctx context.Context, in <-chan int) <-chan int { out := make(chan int); var wg sync.WaitGroup; for range 2 { wg.Go(func() { GiveAll(ctx, in, out) }) }; go func() { wg.Wait(); close(out) }(); return out }
checked func Feed(ctx context.Context, out chan<- int) requires owns(out) { defer close(out); for { select { case out <- 1: case <-ctx.Done(): return } } }
pure type Watcher struct { ctx context.Context; N int }
checked func (w *Watcher) Run() requires owns(w) { for until ended(w.ctx) invariant w.ctx == old(w.ctx) { if err := w.ctx.Err(); err != nil { return }; w.N = 1; pause() } }
pure type Job struct { ctx context.Context; stop context.CancelFunc } requires owns(stop) && (!ends(stop) || ends(ctx))
checked func StopJob(j *Job) requires owns(j) { pause(); j.stop() }
pure type Left struct { mu sync.Mutex; N int }
pure type Right struct { mu sync.Mutex; N int }
trusted func yes() bool
trusted func some() int
checked func LockLeft(l *Left) requires shared(l) { l.mu.Lock(); l.mu.Unlock() }
checked func Consume(in <-chan int) { for range in { } }
checked func Consumer(in <-chan int) { go Consume(in) }
checked func Double(in <-chan int) <-chan int { out := make(chan int); go func() { defer close(out); for x := range in { out <- x + x } }(); return out }
checked func Fill(out chan<- int) requires sends(out) { for range 2 { out <- 1 } }
checked func FillAndClose(out chan<- int) requires owns(out) { defer close(out); out <- 1 }
pure type Box struct { Out chan<- int } requires owns(Out)
checked func FillBox(x *Box) requires owns(x) { x.Out <- 1; close(x.Out) }
trusted func pause()
trusted func After() <-chan int ensures owns(<-result) && coming(result) == 1 && arrives(result)
checked func UntilQuit(out chan<- int, quit <-chan int) preserves owns(<-quit) requires sends(out) && coming(quit) == 1 ensures coming(quit) == 0 { for { select { case out <- 1: case <-quit: return } } }
checked func Poll(in <-chan int) { for { select { case _, ok := <-in: if !ok { return }; default: pause() } } }
checked func Quit(in, done <-chan int) { for { select { case <-done: return; case <-in: default: pause() } } }
`
	const more = "q := make(chan int, %d); promise owed(q) == 1; d := make(chan struct{}); "
	const start = "a := make(chan int); b := make(chan int); c := make(chan int, %d); promise owed(c) == 2; var wg sync.WaitGroup; l := &Left{N: 0}; m := &Right{N: 0}; ctx, cancel := context.WithCancel(context.Background()); ctx2, stop := context.WithCancel(ctx); "
	type result struct {
		body string
		err  error
	}
	all := make([]result, programs)
	shapes, quitting := hangShapes(), quitShapes()
	each(programs, func(i int) {
		r := rand.New(rand.NewPCG(uint64(i+seed), 5))
		p := shapes[r.IntN(len(shapes))].copy()
		quits := i%2 == 1
		if quits && r.IntN(4) > 0 {
			p = quitting[r.IntN(len(quitting))].copy()
		}
		if len(p.blocks()) > 0 && r.IntN(3) == 0 { // two at once
			p.in = append(p.in, shapes[r.IntN(len(shapes))].copy().in...)
		}
		for range r.IntN(5) {
			p.change(r, quits)
		}
		body := fmt.Sprintf(start, r.IntN(3)) + p.String()
		if quits {
			body = fmt.Sprintf(more, r.IntN(2)) + body
		}
		_, _, err := process("t.cube", []byte(header+"checked func F() { "+body+" }"))
		if err != nil && strings.Contains(err.Error(), "bug in gocube") {
			t.Error(err)
		}
		all[i] = result{body, err}
	})
	src, funcs, runs, accepted, refused := header, "", "", 0, 0
	for i, p := range all {
		if p.err == nil {
			accepted++
			src += fmt.Sprintf("checked func Good%d() { %s }\n", i, p.body)
			runs += fmt.Sprintf("try(\"Good%d\", Good%d, 6)\n", i, i)
		} else if strings.Contains(p.err.Error(), "possible deadlock") && refused < 200 && !strings.Contains(p.body, "for { ") && !strings.Contains(p.body, "until ") && !strings.Contains(p.body, "Poll(") && !strings.Contains(p.body, "Watch(") && !strings.Contains(p.body, "Run(") && !strings.Contains(p.body, "Feed(") && !strings.Contains(p.body, "Spam(") && !strings.Contains(p.body, "Quit(") && !strings.Contains(p.body, "return; ") {
			refused++
			funcs += fmt.Sprintf("func Bad%d() { %s }\n", i, erased(p.body))
			runs += fmt.Sprintf("try(\"Bad%d\", Bad%d, 2)\n", i, i)
		}
	}
	// Each was checked alone. Together, the ctx in a Watcher of one could be that of another.
	mayHang(t)
	_, out, err := process("t.cube", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	text := strings.ReplaceAll(string(out)+funcs, "stop := context.WithCancel(ctx); ", "stop := context.WithCancel(ctx); _, _, _, _, _, _, _, _, _, _ = a, b, c, l, m, &wg, ctx, cancel, ctx2, stop; ")
	text = strings.ReplaceAll(text, "d := make(chan struct{}); ", "d := make(chan struct{}); _, _ = q, d; ")
	text = strings.Replace(text, `import ("sync"; "context")`, `import ("sync"; "context"; "fmt"; "math/rand/v2"; "runtime"; "time")
func yes() bool { runtime.Gosched(); return rand.IntN(2) == 0 }
func some() int { return rand.IntN(3) }
func Derived(ctx context.Context) context.Context { return context.WithValue(ctx, "k", 1) }
func pause() { time.Sleep(time.Microsecond) }
func After() <-chan int { t := make(chan int, 1); t <- 1; return t }
func try(name string, f func(), times int) {
	for range times {
		before := runtime.NumGoroutine()
		go f()
		ended := false
		for i := 0; i < 1100 && !ended; i++ {
			if i < 1000 { runtime.Gosched() } else { time.Sleep(20 * time.Microsecond) }
			ended = runtime.NumGoroutine() <= before
		}
		if !ended && name[0] == 'G' { // maybe the computer is only slow
			time.Sleep(300 * time.Millisecond)
			ended = runtime.NumGoroutine() <= before
		}
		if !ended { fmt.Println("HANGS", name); return }
	}
}
`, 1)
	file := filepath.Join(t.TempDir(), "main.go")
	if err := os.WriteFile(file, []byte(text+"func main() { "+runs+" }"), 0o644); err != nil {
		t.Fatal(err)
	}
	printed, err := exec.Command("go", "run", file).CombinedOutput()
	lines := string(printed)
	hung := 0
	for i, p := range all {
		if strings.Contains(lines, fmt.Sprintf("HANGS Good%d\n", i)) {
			t.Errorf("accepted, but it hangs:\n%s", p.body)
		}
		if strings.Contains(lines, fmt.Sprintf("HANGS Bad%d\n", i)) {
			hung++
		}
	}
	if err != nil {
		t.Fatalf("%v\n%.3000s", err, printed)
	}
	if accepted < programs/20 {
		t.Errorf("only %d of %d accepted", accepted, programs)
	}
	t.Logf("%d of %d programs accepted. Of %d refused because they may hang, %d did", accepted, programs, refused, hung)
}
