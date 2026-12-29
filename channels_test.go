package main

import (
	"fmt"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

var channelling = racing + `pure type Job struct { N int } requires 0 <= N
pure type Span struct { Lo, Hi int } requires Lo < Hi
pure type Req struct { N int; Reply chan int } requires owns(Reply)
pure type Pack struct { J *Job; N int } requires owns(J)
pure type Counter struct { mu sync.Mutex; Count int } requires 0 <= Count
pure type Topic struct { mu sync.Mutex; closed bool; subs chan int } requires closed || owns(subs)
checked func Get(c *Counter) int requires shared(c) ensures 0 <= result { c.mu.Lock(); x := c.Count; c.mu.Unlock(); return x }
checked func Emit(out chan<- int, n int) requires sends(out) { out <- n }
checked func Finish(out chan<- int) requires owns(out) { close(out) }
`

func TestChannels(t *testing.T) {
	for name, src := range map[string]string{
		"make and send":           `checked func F() { ch := make(chan int, 2); ch <- 1; ch <- 2; close(ch) }`,
		"make in a literal":       `checked func F(n int, out chan<- *Req) requires sends(out) { out <- &Req{N: n, Reply: make(chan int, 1)} }`,
		"make in a return":        `checked func F(n int) chan int requires 0 <= n ensures owns(result) { return make(chan int, n) }`,
		"make in an argument":     `checked func F() { Finish(make(chan int)) }`,
		"generator":               `checked func F(n int) <-chan int { out := make(chan int); go func() { defer close(out); for i := 0; i < n; i++ { out <- i } }(); return out }`,
		"receive an int":          `checked func F(in <-chan int) int { return <-in }`,
		"receive in a sum":        `checked func F(in <-chan int) int { x := <-in + 1; return x + <-in }`,
		"receive in a condition":  `checked func F(in <-chan bool, b bool) int { if b && <-in { return 1 }; return 2 }`,
		"receive and drop":        `checked func F(in <-chan struct{}) { <-in }`,
		"receive into a field":    `checked func F(p *Account, in <-chan int) preserves owns(p) { p.Balance = <-in }`,
		"receive in a loop":       `checked func F(in <-chan int) { for <-in > 0 { } }`,
		"assign to old":           `checked func F(in <-chan int) int { x := 1; ok := true; x, ok = <-in; if ok { return x }; return 0 }`,
		"zero when closed":        `checked func F(in <-chan int) int ensures 0 <= result { x, ok := <-in; if ok { return 0 }; return x }`,
		"own what comes":          `checked func F(in <-chan *Job) int ensures 0 <= result { j, ok := <-in; if !ok { return 0 }; j.N = 3; return j.N }`,
		"send on what comes":      `checked func F(in <-chan *Job, out chan<- *Job) requires sends(out) { if j, ok := <-in; ok { j.N = 1; out <- j } }`,
		"look at nil":             `checked func F(in <-chan *Job) int ensures 0 <= result { j := <-in; if j == nil { return 0 }; return j.N }`,
		"what the type requires":  `checked func F(in <-chan Span) { for s := range in { assert s.Lo < s.Hi } }`,
		"zero isn't allowed":      `checked func F(in <-chan Span) int { s, ok := <-in; if ok { return s.Hi }; return 0 }`,
		"keep what comes":         `checked func F(in <-chan *Job) *Job ensures err || owns(result) { for j := range in { return j }; return nil }`,
		"range":                   `checked func F(in <-chan *Job) { for j := range in { j.N = 1 } }`,
		"range without a name":    `checked func F(in <-chan int) { for range in { } }`,
		"range with invariant":    `checked func F(in <-chan int) int ensures 0 <= result { n := 0; for x := range in invariant 0 <= n { if x > n { n = x } }; return n }`,
		"send a new one":          `checked func F(out chan<- *Job) requires sends(out) { out <- &Job{1} }`,
		"send in a loop":          `checked func F(out chan<- *Job, n int) requires sends(out) { for i := range n { j := &Job{i}; out <- j } }`,
		"send a struct that owns": `checked func F(out chan<- Pack, in <-chan Pack) requires sends(out) { j := &Job{1}; out <- Pack{j, 2}; for p := range in { p.J.N = 4 } }`,
		"send a shared one":       `checked func F(ch chan *Counter) requires sends(ch) { c := &Counter{Count: 1}; ch <- c; x := Get(c); d := <-ch; y := Get(d) }`,
		"reply":                   `checked func F(in <-chan *Req) { for r := range in { r.Reply <- r.N; close(r.Reply); r.Reply = make(chan int) } }`,
		"lend to a func":          `checked func F() { ch := make(chan int, 3); Emit(ch, 1); Emit(ch, 2); close(ch) }`,
		"give to a func":          `checked func F() { ch := make(chan int, 3); Emit(ch, 1); Finish(ch) }`,
		"many senders":            `checked func F(n int) { ch := make(chan int, 100); var wg sync.WaitGroup; for i := 0; i < n; i++ { k := i; wg.Go(func() { ch <- k }) }; wg.Wait(); close(ch) }`,
		"many senders, for good":  `checked func F(n int) <-chan int { ch := make(chan int); for range n { go Emit(ch, 1) }; return ch }`,
		"wait and close":          `checked func F(n int) <-chan int { ch := make(chan int); var wg sync.WaitGroup; for range n { wg.Go(func() { ch <- 1 }) }; go func() { wg.Wait(); close(ch) }(); return ch }`,
		"wait and close twice":    `checked func F() { ch := make(chan int); var wg sync.WaitGroup; var all sync.WaitGroup; wg.Go(func() { ch <- 1 }); all.Go(func() { wg.Wait(); close(ch) }); for range ch { }; all.Wait() }`,
		"workers":                 `checked func F(n int) { ch := make(chan int); var wg sync.WaitGroup; for range 3 { wg.Go(func() { for x := range ch { } }) }; for i := 0; i < n; i++ { ch <- i }; close(ch); wg.Wait() }`,
		"worker that stops":       `checked func F(n int) { ch := make(chan int); var wg sync.WaitGroup; wg.Go(func() { for x := range ch { if x == 0 { return } } }); ch <- 0; wg.Wait(); close(ch) }`,
		"own it and stop":         `checked func F() { ch := make(chan int, 1); ch <- 1; for x := range ch { break }; close(ch) }`,
		"open while lent":         `checked func F(ch chan *Job) requires sends(ch) { j := <-ch; j.N = 1; ch <- j }`,
		"select":                  `checked func F(in <-chan *Job, done <-chan struct{}, out chan<- *Job) requires sends(out) { for { select { case <-done: return; case j, ok := <-in: if !ok { return }; j.N = 2; select { case out <- j: case <-done: return } } } }`,
		"select with default":     `checked func F(out chan<- int) bool requires sends(out) { select { case out <- 1: return true; default: return false } }`,
		"select keeps the rest":   `checked func F(out chan<- *Job, p *Job) requires sends(out) && owns(p) { select { case out <- p: default: p.N = 1 } }`,
		"break leaves a select":   `checked func F(in <-chan int) int ensures result == 1 || result == 2 { x := 1; select { case y := <-in: if y > 0 { break }; x = 2; default: }; return x }`,
		"select into a field":     `checked func F(p *Account, in <-chan int) preserves owns(p) { select { case p.Balance = <-in: default: } }`,
		"select for ever":         `checked func F() int { select { } }`,
		"nil channel":             `checked func F(b bool, in <-chan int) { var ch <-chan int; if b { ch = in }; if ch != nil { <-ch } }`,
		"compare":                 `checked func F(a, b chan int) bool { return a == b }`,
		"closed under a lock":     `checked func F(t *Topic) requires shared(t) { t.mu.Lock(); defer t.mu.Unlock(); if t.closed { return }; t.closed = true; close(t.subs) }`,
		"send under a lock":       `checked func F(t *Topic, n int) requires shared(t) { t.mu.Lock(); defer t.mu.Unlock(); if t.closed { return }; select { case t.subs <- n: default: } }`,
		"make a topic":            `checked func F() *Topic ensures shared(result) { return &Topic{subs: make(chan int, 1)} }`,
		"pass on slices":          `checked func F(out chan<- []int) requires sends(out) { xs := make([]int, 3); xs[0] = 1; out <- xs }`,
		"channel of channels":     `checked func F(in <-chan chan int) int { for ch := range in { return <-ch }; return 0 }`,
		"generic receive":         `checked func F[A any](in <-chan int, x A) A { <-in; return x }`,
		"two rights":              `checked func F(a, b chan int) requires owns(a) && owns(b) { close(a); b <- 1; close(b) }`,
		"trusted":                 "trusted type context.Context\ntrusted func (ctx context.Context) Done() <-chan struct{}\nchecked func F(ctx context.Context, in <-chan int) int { select { case <-ctx.Done(): return 0; case x := <-in: return x } }",
	} {
		if name == "keep what comes" {
			src = strings.Replace(src, "err ||", "result == nil ||", 1)
		}
		full := channelling + src
		if name == "trusted" {
			full = strings.Replace(full, `import "sync"`, "import (\"sync\"; \"context\")", 1)
		}
		if hangsToo(t, full, name, "channel of channels", "give to a func", "make and send", "many senders", "worker that stops", "own it and stop", "select for ever", "lend to a func") {
			continue
		}
		if err := goCheck(full); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestChannelsReject(t *testing.T) {
	const wg = "var wg sync.WaitGroup; "
	for name, c := range map[string]struct{ src, want string }{
		// Panics
		"send after close":         {`checked func F() { ch := make(chan int, 1); close(ch); ch <- 1 }`, "it was closed on line"},
		"close twice":              {`checked func F() { ch := make(chan int, 1); close(ch); close(ch) }`, "it was closed on line"},
		"close and defer":          {`checked func F(b bool) { ch := make(chan int, 1); defer close(ch); if b { close(ch) } }`, "it was closed on line"},
		"close through an alias":   {`checked func F() { ch := make(chan int, 1); also := ch; close(also); ch <- 1 }`, "it was closed on line"},
		"close in one branch":      {`checked func F(b bool) { ch := make(chan int, 1); if b { close(ch) }; ch <- 1 }`, "it was closed on line"},
		"close in a loop":          {`checked func F(n int) { ch := make(chan int, 1); for i := 0; i < n; i++ { close(ch) } }`, "it was closed on line"},
		"send without a right":     {`checked func F(ch chan int) { ch <- 1 }`, "requires sends(ch)"},
		"close without a right":    {`checked func F(ch chan int) { close(ch) }`, "still open here"},
		"close a loan":             {`checked func F(ch chan int) requires sends(ch) { close(ch) }`, "may only send on ch"},
		"give away a loan":         {`checked func F(ch chan int) requires sends(ch) { Finish(ch) }`, "says sends and not owns"},
		"after giving it away":     {`checked func F() { ch := make(chan int, 3); Finish(ch); ch <- 1 }`, "Finish took owns(ch)"},
		"close next to a sender":   {`checked func F() { ch := make(chan int); ` + wg + `wg.Go(func() { ch <- 1 }); close(ch); wg.Wait() }`, "may still send on ch"},
		"close next to many":       {`checked func F(n int) { ch := make(chan int); ` + wg + `for range n { wg.Go(func() { ch <- 1 }) }; close(ch); wg.Wait() }`, "may still send on ch"},
		"close after go":           {`checked func F() { ch := make(chan int); go Emit(ch, 1); close(ch) }`, "may still send on ch"},
		"send next to a closer":    {`checked func F() { ch := make(chan int); go func() { close(ch) }(); ch <- 1 }`, "may close it at any time"},
		"two closers":              {`checked func F() { ch := make(chan int); go Finish(ch); go Finish(ch) }`, "may close it at any time"},
		"workers that close":       {`checked func F() { ch := make(chan int); for range 3 { go Finish(ch) } }`, "may close it at any time"},
		"workers with workers":     {`checked func F() { ch := make(chan int, 9); ` + wg + `for range 2 { wg.Go(func() { go Emit(ch, 1) }) }; wg.Wait(); close(ch) }`, "leaves another goroutine running"},
		"readers with readers":     {`checked func F(p *Account) requires owns(p) { ` + wg + `for range 2 { wg.Go(func() { go Peek(p) }) }; wg.Wait(); p.Balance = 1 }`, "leaves another goroutine running"},
		"no wait before close":     {`checked func F() { ch := make(chan int); ` + wg + `wg.Go(func() { ch <- 1 }); go func() { close(ch); wg.Wait() }() }`, "may still send on ch"},
		"the wrong group":          {`checked func F() { ch := make(chan int); var a sync.WaitGroup; var b sync.WaitGroup; a.Go(func() { ch <- 1 }); go func() { b.Wait(); close(ch) }(); a.Wait() }`, "may still send on ch"},
		"loan kept by go":          {`checked func F(ch chan int) requires sends(ch) { go Emit(ch, 1) }`, "nobody sends on ch any more"},
		"owned, but lent for good": {`checked func F(ch chan int) preserves owns(ch) { go Emit(ch, 1) }`, "may still send on ch"},
		"nil":                      {`checked func F() { var ch chan int; ch <- 1 }`, "nil channel"},
		"negative room":            {`checked func F(n int) { ch := make(chan int, n) }`, "isn't negative"},
		"send in a select":         {`checked func F(ch chan int) { select { case ch <- 1: default: } }`, "requires sends(ch)"},
		"unlock with it closed":    {`checked func F(t *Topic) requires shared(t) { t.mu.Lock(); if !t.closed { close(t.subs) }; t.mu.Unlock() }`, "it was closed on line"},
		"sent away in a request":   {`checked func F(out chan<- *Req) requires sends(out) { ch := make(chan int); out <- &Req{N: 1, Reply: ch}; close(ch) }`, "gave away the right"},

		// Races
		"use after send":          {`checked func F(out chan<- *Job, j *Job) requires sends(out) && owns(j) { out <- j; j.N = 1 }`, "j was sent away on line"},
		"read after send":         {`checked func F(out chan<- *Job, j *Job) int requires sends(out) && owns(j) { out <- j; return j.N }`, "j was sent away on line"},
		"send twice":              {`checked func F(out chan<- *Job, j *Job) requires sends(out) && owns(j) { out <- j; out <- j }`, "j was sent away on line"},
		"send in every round":     {`checked func F(out chan<- *Job, j *Job, n int) requires sends(out) && owns(j) { for range n { out <- j } }`, "j was sent away on line"},
		"send an alias":           {`checked func F(out chan<- *Job, j *Job) requires sends(out) && owns(j) { k := j; out <- k; j.N = 1 }`, "j was sent away on line"},
		"send something borrowed": {`checked func F(out chan<- *Job, j *Job) requires sends(out) && reads(j) { out <- j }`, "says reads and not owns"},
		"send while read":         {`checked func F(out chan<- *Account, p *Account) requires sends(out) && owns(p) { ` + wg + `wg.Go(func() { x := Peek(p) }); out <- p; wg.Wait() }`, "may still be reading p"},
		"send inside a struct":    {`checked func F(out chan<- Pack) requires sends(out) { j := &Job{1}; out <- Pack{j, 2}; j.N = 2 }`, "j was sent away on line"},
		"sent by a goroutine":     {`checked func F(out chan *Job, j *Job) requires owns(out) && owns(j) { go func() { out <- j }(); j.N = 1 }`, "possible race"},
		"write to a sent slice":   {`checked func F(out chan<- []int) requires sends(out) { xs := make([]int, 3); out <- xs; xs[0] = 1 }`, "used as a value"},
		"send a borrowed slice":   {`checked func F(out chan<- []int, xs []int) requires sends(out) && reads(xs) { out <- xs }`, "only borrowed"},
		"select, then use":        {`checked func F(out chan<- *Job, p *Job) requires sends(out) && owns(p) { select { case out <- p: default: }; p.N = 1 }`, "p was sent away on line"},
		"shared, without a lock":  {`checked func F(in <-chan *Counter) { for c := range in { c.Count = 1 } }`, "is shared, so lock"},
		"unknown":                 {`checked func F(out chan<- *Job, j *Job) requires sends(out) { out <- j }`, "owns(j)"},
		"nil is no job":           {`checked func F(out chan<- *Job) requires sends(out) { out <- nil }`, "nil"},
		"any type":                {`checked func F[A any](in <-chan A, out chan<- A) requires sends(out) { for x := range in { out <- x; out <- x } }`, "could be a pointer"},

		// The zero value
		"nil from a closed one": {`checked func F(in <-chan *Job) int { j := <-in; return j.N }`, "gives nil if the channel is closed"},
		"zero isn't allowed":    {`checked func F(in <-chan Span) int { s := <-in; return s.Hi }`, "its type doesn't allow"},
		"ok not looked at":      {`checked func F(in <-chan Span) int { s, ok := <-in; return s.Hi }`, "look at ok first"},
		"not ok":                {`checked func F(in <-chan *Job) int { j, ok := <-in; if !ok { return j.N }; return 0 }`, "nil here"},
		"positive":              {`checked func F(in <-chan int) int ensures 0 <= result { return <-in }`, "what is ensured"},
		"open for a goroutine":  {`checked func F() { ch := make(chan *Job, 1); ` + wg + `wg.Go(func() { j := <-ch; j.N = 1 }); close(ch); wg.Wait() }`, "gives nil if the channel is closed"},

		// Hanging, as far as it's noticed
		"range over your own": {`checked func F() { ch := make(chan int, 1); ch <- 1; for x := range ch { } }`, "this loop never ends"},
		"range over a loan":   {`checked func F(ch chan int) requires sends(ch) { for x := range ch { } }`, "this loop never ends"},
		"forgot to close":     {`checked func F() { ch := make(chan int); ` + wg + `wg.Go(func() { for x := range ch { } }); ch <- 1; wg.Wait() }`, "Only this func can close it"},
		"forgot, with many":   {`checked func F() { ch := make(chan int); ` + wg + `for range 3 { wg.Go(func() { for x := range ch { } }) }; ch <- 1; wg.Wait() }`, "Only this func can close it"},

		// Not like this
		"send the wrong way":    {`checked func F(in <-chan int) { in <- 1 }`, "only for receiving"},
		"receive the wrong way": {`checked func F(out chan<- int) { <-out }`, "only for sending"},
		"close the wrong way":   {`checked func F(in <-chan int) { close(in) }`, "only for receiving"},
		"right to receive":      {`checked func F(in <-chan int) requires sends(in) { }`, "only needs a right if"},
		"sends of a pointer":    {`checked func F(p *Job) requires sends(p) { }`, "sends needs a channel"},
		"reads of a channel":    {`checked func F(p chan int) requires reads(p) { }`, "use sends"},
		"ensures sends":         {`checked func F(p chan int) preserves sends(p) { }`, "goes back by itself"},
		"wrong element":         {`checked func F(ch chan int) requires sends(ch) { ch <- true }`, "type mismatch"},
		"wrong direction":       {`checked func F(in <-chan int) chan int { return in }`, "type mismatch"},
		"pure send":             {`pure func F(ch chan int) int { ch <- 1; return 1 }`, "only a checked func"},
		"pure receive":          {`pure func F(ch chan int) int { return <-ch }`, "only a checked func"},
		"pure make":             {`pure func F(n int) int { ch := make(chan int); return 1 }`, "only a checked func"},
		"receive in a contract": {`checked func F(ch chan int) requires <-ch == 1 { }`, "only a checked func"},
		"in a func literal":     {`checked func F(ch chan int) func(int) int { return func(n int) int { return <-ch } }`, "may never come"},
		"a mutex by value":      {`checked func F(ch chan Counter) { }`, "mutex"},
		"select on nothing":     {`checked func F(b bool) { select { case b: } }`, ""},
		"receive in a place":    {`checked func F(ch chan int) { xs := make([]int, 9); xs[<-ch] = 1 }`, "line of its own"},
	} {
		err := goCheck(channelling + c.src)
		if err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		} else {
			t.Logf("refused %s: %v", name, err)
		}
	}
}

// What a goroutine gets under a lock or from a channel may be something that the code
// around it had when the goroutine was started.
func TestReceivedLater(t *testing.T) {
	for name, src := range map[string]string{
		"channel": `checked func F(p *Job, n int) requires owns(p) { ch := make(chan *Job); go func() { q := <-ch; if q == p { assert n == 3 } }(); ch <- p }`,
		"lock":    `pure type Crate struct { mu sync.Mutex; It *Job } requires owns(It); checked func F(b *Crate, p *Job, n int) requires shared(b) && owns(p) { go func() { b.mu.Lock(); if b.It == p { assert n == 3 }; b.mu.Unlock() }(); b.mu.Lock(); b.It = p; b.mu.Unlock() }`,
		"call":    `checked func Take(ch <-chan *Job) *Job ensures result == nil || owns(result) { return <-ch }; checked func F(p *Job, n int) requires owns(p) { ch := make(chan *Job); go func() { q := Take(ch); if q != nil && q == p { assert n == 3 } }(); ch <- p }`,
	} {
		if err := goCheck(channelling + src); err == nil || !strings.Contains(err.Error(), "can't prove this") {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// TestChannelsRandom writes programs with goroutines, channels and aliases, and keeps each
// statement that the checker accepts. Go then runs them, with its race detector on. None
// may race, crash or find a value that differs from what was proved.
//
// It also runs programs that end with a statement that was refused. Those may be fine, and
// how many are says how much the checker asks for that isn't needed.
func TestChannelsRandom(t *testing.T) {
	racingPrograms{
		start: "a := &Job{1}; b := &Job{2}; c := make(chan *Job, 40); d := make(chan *Job, 40); e := make(chan int, 40); var wg sync.WaitGroup; ",
		used:  "a, b, c, d, e",
		header: `package main
import "sync"
pure type Job struct { N int }
trusted func must(a, b int) requires a == b
trusted func use(n int)
checked func Emit(out chan<- int, n int) requires sends(out) { out <- n }
checked func Pass(out chan<- *Job, j *Job) requires sends(out) && owns(j) { out <- j }
checked func Take(in <-chan *Job) *Job ensures result == nil || owns(result) { return <-in }
checked func Finish(out chan<- *Job) requires owns(out) { close(out) }
`,
		stmt: func(r *rand.Rand, step int) string { return chanStmt(r, 0) },
	}.run(t)
}

// racingPrograms are random programs to run with the race detector on.
type racingPrograms struct {
	header, start, used string                              // used has the variables of start
	stmt                func(r *rand.Rand, step int) string // one of 14
}

func (p racingPrograms) run(t *testing.T) {
	mayHang(t) // hangs_test.go has random programs for that
	programs, seed := 60, 1
	fmt.Sscan(os.Getenv("PROGRAMS"), &programs)
	fmt.Sscan(os.Getenv("SEED"), &seed)
	header, start, used := p.header, p.start, p.used
	check := func(body string) error {
		_, _, err := process("t.cube", []byte(header+"checked func F() { "+body+"wg.Wait() }"))
		return err
	}
	good, bad := make([]string, programs), make([]string, programs)
	each(programs, func(i int) {
		r := rand.New(rand.NewPCG(uint64(i+seed), 11))
		body := start
		for step := range 14 {
			next := body + p.stmt(r, step) + "; "
			if check(next) == nil {
				body = next
			} else if r.IntN(3) == 0 || bad[i] == "" {
				bad[i] = next
			}
		}
		good[i] = body
	})

	src, run := header, ""
	for i, b := range good {
		src += fmt.Sprintf("checked func Good%d() { %swg.Wait() }\n", i, b)
		run += fmt.Sprintf("try(\"Good%d\", Good%d); ", i, i)
	}
	_, out, err := process("t.cube", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	text := string(out)
	for i, b := range bad {
		if b != "" {
			text += fmt.Sprintf("func Bad%d() { %swg.Wait() }\n", i, erased(b))
			run += fmt.Sprintf("try(\"Bad%d\", Bad%d); ", i, i)
		}
	}
	text = strings.ReplaceAll(text, "var wg sync.WaitGroup; ", "var wg sync.WaitGroup; "+strings.Repeat("_, ", strings.Count(used, ","))+"_ = "+used+"; ")
	text = regexp.MustCompile(`go ([A-Z]\w*\([^()]*\))`).ReplaceAllString(text, "go func() { $1 }()")
	text = strings.ReplaceAll(text, "func() {", "func() { defer caught();")
	text = strings.Replace(text, `import "sync"`, `import ("sync"; "fmt"; "os"; "runtime/debug"; "time")
func use(n int) { }
func use2() bool { return time.Now().UnixNano()&1024 == 0 }
func must(a, b int) { if a != b { panic("wrong value") } }
func caught() { if r := recover(); r != nil { fmt.Fprintf(os.Stderr, "==================\nCRASH %v\n%s\n==================\n", r, debug.Stack()) } }
func try(name string, f func()) {
	for range 4 {
		done := make(chan bool, 1)
		go func() { defer func() { done <- true }(); defer caught(); f() }()
		select { case <-done: fmt.Println("FINISHED", name) ; case <-time.After(4 * time.Millisecond): }
	}
}
`, 1)
	file := filepath.Join(t.TempDir(), "main.go")
	if err := os.WriteFile(file, []byte(text+"func main() { "+run+"time.Sleep(50 * time.Millisecond) }"), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", "-race", file)
	cmd.Env = append(os.Environ(), "GORACE=exitcode=0")
	printed, err := cmd.CombinedOutput()
	if err != nil {
		if strings.Contains(string(printed), "-race") {
			t.Skipf("no race detector here: %s", printed)
		}
		t.Fatalf("%v\n%.3000s", err, printed)
	}
	wrong := map[string]string{}
	name := regexp.MustCompile(`main\.((?:Good|Bad)\d+)`)
	for _, report := range strings.Split(string(printed), "==================") {
		if m := name.FindStringSubmatch(report); m != nil && wrong[m[1]] == "" {
			wrong[m[1]] = report
		}
	}
	refused, justly, finished := 0, 0, 0
	length := 0
	for i := range programs {
		length += strings.Count(good[i], "; ") - strings.Count(start, "; ")
		if strings.Contains(string(printed), fmt.Sprintf("FINISHED Good%d\n", i)) {
			finished++
		}
		if report := wrong[fmt.Sprintf("Good%d", i)]; report != "" {
			t.Errorf("accepted, but:\n%s\n%s", good[i], report)
		}
		if bad[i] != "" {
			refused++
			if wrong[fmt.Sprintf("Bad%d", i)] != "" {
				justly++
			} else {
				t.Logf("refused, and nothing went wrong: %v\n%s", check(bad[i]), strings.TrimPrefix(bad[i], start))
			}
		}
	}
	t.Logf("%d programs accepted, with %d statements. Of %d refused, %d raced or crashed. %d of those accepted never finished", programs, length, refused, justly, programs-finished)
}

func chanStmt(r *rand.Rand, depth int) string {
	pick := func(from ...string) string { return from[r.IntN(len(from))] }
	job, ch := pick("a", "b"), pick("c", "d")
	n := r.IntN(3)
	inner := func() string {
		s := chanStmt(r, depth+1)
		if r.IntN(2) == 0 {
			s += "; " + chanStmt(r, depth+1)
		}
		return s
	}
	kinds := 22
	if depth > 0 {
		kinds = 14
	}
	switch r.IntN(kinds) {
	case 0:
		return fmt.Sprintf("%s.N = %d", job, n)
	case 1:
		return fmt.Sprintf("use(%s.N)", job)
	case 2:
		return fmt.Sprintf("must(%s.N, %d)", job, n)
	case 3:
		return ch + " <- " + job
	case 4:
		return fmt.Sprintf("%s <- &Job{%d}", ch, n)
	case 5:
		return fmt.Sprintf("e <- %d", n)
	case 6:
		return fmt.Sprintf("if q, ok := <-%s; ok { q.N = %d; use(%s.N); must(q.N, %d) }", ch, n, pick("q", job), n)
	case 7:
		return fmt.Sprintf("if q := Take(%s); q != nil { if q == %s { must(1, 2) }; use(q.N) }", ch, job)
	case 8:
		return "close(" + pick("c", "d", "e") + ")"
	case 9:
		return fmt.Sprintf("select { case %s <- %s: default: %s.N = %d }", ch, job, job, n)
	case 10:
		return fmt.Sprintf("select { case q := <-%s: if q != nil { q.N = %d; %s <- q }; case e <- %d: default: }", pick("c", "d"), n, ch, n)
	case 11:
		return fmt.Sprintf("for q := range %s { q.N = %d }", ch, n)
	case 12:
		return pick("Pass("+ch+", "+job+")", "Finish("+ch+")", "Emit(e, 1)")
	case 13:
		if r.IntN(5) > 0 {
			return fmt.Sprintf("use(%s.N)", job)
		}
		return fmt.Sprintf("%s = &Job{%d}", job, n) // then no goroutine can use it
	case 14, 15:
		return "wg.Go(func() { " + inner() + " })"
	case 16:
		return "go func() { " + inner() + " }()"
	case 17:
		return "for range 2 { wg.Go(func() { " + inner() + " }) }"
	case 18:
		return "wg.Wait()"
	case 19:
		return "go func() { wg.Wait(); " + inner() + " }()"
	case 20:
		return "for range 2 { wg.Go(func() { go func() { " + inner() + " }() }) }"
	}
	return "for range 2 { " + inner() + " }"
}
