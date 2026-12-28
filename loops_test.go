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

const polling = `package main
import ("context"; "time"; "sync")
trusted type context.Context
trusted type time.Duration
trusted func time.Sleep(d time.Duration)
trusted func short() time.Duration
trusted func ready() bool
trusted func (ctx context.Context) Err() error ensures err != nil || !ended(ctx)
trusted pure func (ctx context.Context) Done() <-chan struct{} ensures !ends(ctx) || ends(result)
trusted func soon(ctx context.Context) context.Context ensures ends(result)
trusted func some() context.Context
checked func Poll(ctx context.Context) bool requires ends(ctx) ensures !result || !ended(ctx) {
	for until ended(ctx) { if err := ctx.Err(); err != nil { return false }; if ready() { return true }; time.Sleep(short()) } }
func short() time.Duration { return 0 }
func ready() bool { return true }
func some() context.Context { return nil }
func soon(ctx context.Context) context.Context { return ctx }
checked func Quit(done <-chan struct{}) { for { select { case <-done: return; default: }; time.Sleep(short()) } }
pure type Work struct { ctx context.Context; N int } requires ends(ctx)
checked func (w *Work) Next() bool preserves owns(w) ensures w.ctx == old(w.ctx) && (!result || !ended(w.ctx)) { if err := w.ctx.Err(); err != nil { return false }; w.N = 1; return true }
pure type Shelf struct { mu sync.Mutex; N int }
`

func TestLoopsEnd(t *testing.T) {
	for name, src := range map[string]string{
		"poll in a loop":      `checked func F(ctx context.Context) requires ends(ctx) { for until ended(ctx) { ok := Poll(ctx); if !ok { return } } }`,
		"with a timeout":      `checked func F(ctx context.Context) { c := soon(ctx); Poll(c) }`,
		"a struct has it":     `checked func F(w *Work) requires owns(w) { for until ended(w.ctx) invariant w.ctx == old(w.ctx) { ok := w.Next(); if !ok { return } } }`,
		"poll a channel":      `checked func F() { done := make(chan struct{}); var wg sync.WaitGroup; wg.Go(func() { Quit(done) }); time.Sleep(short()); close(done); wg.Wait() }`,
		"receive with ok":     `checked func F(in <-chan int) int { n := 0; for { x, ok := <-in; if !ok { return n }; n += x } }`,
		"data and quit":       `checked func F(in <-chan int, done <-chan struct{}) { for { select { case <-done: return; case x := <-in: } } }`,
		"data and quit, used": `checked func G(in <-chan int, done <-chan struct{}) { for { select { case <-done: return; case x := <-in: } } }; checked func F() { in := make(chan int); done := make(chan struct{}); var wg sync.WaitGroup; wg.Go(func() { for { select { case <-done: return; case x := <-in: } } }); close(done); wg.Wait() }`,
		"one of two":          `checked func F(a, b <-chan int) { for until ended(a) { select { case _, ok := <-a: if !ok { return }; case _, ok := <-b: if !ok { return } } } }`,
		"wait for ctx":        `checked func F(ctx context.Context) requires ends(ctx) { <-ctx.Done() }`,
		"serve until done":    `checked func F(ctx context.Context, in <-chan int) requires ends(ctx) { for { select { case <-ctx.Done(): return; case x := <-in: } } }`,
		"send or give up":     `checked func F(ctx context.Context) requires ends(ctx) { ch := make(chan int); select { case ch <- 1: case <-ctx.Done(): } }`,
		"until zero comes":    `checked func F(in <-chan int) { for { x := <-in; if x == 0 { return } } }`,
		"two inside":          `checked func F(ctx context.Context) requires ends(ctx) { for until ended(ctx) { for i := range 3 { }; if err := ctx.Err(); err != nil { return }; for until ended(ctx) { if ready() { break }; if err := ctx.Err(); err != nil { break } } } }`,
		"inner one asks":      `checked func F(ctx context.Context) requires ends(ctx) { for until ended(ctx) { for until ended(ctx) { if err := ctx.Err(); err != nil { return }; if ready() { break } } } }`,
		"counts":              `checked func F(n int) { for i := 0; i < n; i++ { }; for n > 0 { n-- } }`,
		"from both sides":     `checked func F(n int) { i, j := 0, n; for i < j { if ready() { i++ } else { j-- } } }`,
		"continue":            `checked func F(n int) { for n > 0 { if ready() { n--; continue }; n -= 1 } }`,
		"a second round only": `checked func F(b bool) { for b { b = false } }`,
		"never a second":      `checked func F() { for { return } }`,
		"field":               `checked func F(w *Work) requires owns(w) { for w.N > 3 { w.N-- } }`,
		"names of your own":   `checked func F(ends, ended int) int requires ends < ended { until := ends; return until }`,
	} {
		if err := goCheck(polling + src); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
	for name, c := range map[string]struct{ src, want string }{
		"nothing ends it":        {`checked func F(ctx context.Context) { for { if err := ctx.Err(); err != nil { return } } }`, "nothing says what ends it"},
		"maybe it doesn't end":   {`checked func F() { ctx := some(); for until ended(ctx) { if err := ctx.Err(); err != nil { return } } }`, "nothing says who surely ends it"},
		"caller doesn't know":    {`checked func F(ctx context.Context) { Poll(ctx) }`, "ends(ctx)"},
		"never looks":            {`checked func F(ctx context.Context) requires ends(ctx) { for until ended(ctx) { time.Sleep(short()) } }`, "no next round"},
		"looked before":          {`checked func F(ctx context.Context) requires ends(ctx) { err := ctx.Err(); for until ended(ctx) { if err != nil { return } } }`, "no next round"},
		"looks at another":       {`checked func F(a, b context.Context) requires ends(a) && ends(b) { for until ended(a) { if err := b.Err(); err != nil { return } } }`, "no next round"},
		"another each time":      {`checked func F(ctx context.Context) requires ends(ctx) { for invariant ends(ctx) until ended(ctx) { if err := ctx.Err(); err != nil { return }; ctx = soon(ctx) } }`, "no next round"},
		"skips the look":         {`checked func F(ctx context.Context) requires ends(ctx) { for until ended(ctx) { if ready() { continue }; if err := ctx.Err(); err != nil { return } } }`, "no next round"},
		"only looks inside":      {`checked func F(ctx context.Context) requires ends(ctx) { for until ended(ctx) { for i := range 3 { if err := ctx.Err(); err != nil { return } } } }`, "no next round"},
		"leaves the inner one":   {`checked func F(ctx context.Context) requires ends(ctx) { for until ended(ctx) { for until ended(ctx) { if ready() { break }; if err := ctx.Err(); err != nil { return } } } }`, "no next round"},
		"claims it didn't end":   {`checked func F(ctx context.Context) ensures !ended(ctx) { err := ctx.Err() }`, "what is ensured"},
		"says it ended":          {`checked func F(ctx context.Context) error ensures err == nil || ended(ctx) { return nil }`, "only be denied"},
		"denied twice":           {`checked func F(ctx context.Context) ensures !(ready2 && !ended(ctx)) { }`, "only be denied"},
		"compared":               {`checked func F(ctx context.Context, b bool) ensures !ended(ctx) == b { }`, "only be denied"},
		"in an assert":           {`checked func F(ctx context.Context) { assert !ended(ctx) }`, "only for ensures"},
		"in an invariant":        {`checked func F(ctx context.Context) { for i := range 3 invariant !ended(ctx) { } }`, "only for ensures"},
		"in a requires":          {`checked func F(ctx context.Context) requires !ended(ctx) { }`, "only for ensures"},
		"until what":             {`checked func F(b bool) { for until b { } }`, "write until ended(ctx)"},
		"until and decreases":    {`checked func F(n int, ctx context.Context) { for until ended(ctx) decreases n { } }`, "only one"},
		"a shared flag":          {`checked func F(s *Shelf) int requires shared(s) { for { s.mu.Lock(); n := s.N; s.mu.Unlock(); if n > 3 { return n } } }`, "nothing says what ends it"},
		"never closed":           {`checked func F() { done := make(chan struct{}); go Quit(done) }`, "never come"},
		"closed too late":        {`checked func F() { done := make(chan struct{}); var wg sync.WaitGroup; wg.Go(func() { Quit(done) }); wg.Wait(); close(done) }`, "wait for each other"},
		"sums zeros":             {`checked func F(in <-chan int) { n := 0; for { x := <-in; n += x } }`, "nothing says what ends it"},
		"closed goes unnoticed":  {`checked func F(in <-chan int) { for { select { case <-in: default: } } }`, "nothing says what ends it"},
		"wait for any ctx":       {`checked func G(ctx context.Context) { <-ctx.Done() }; checked func F() { G(some()) }`, "may never come"},
		"serve for ever":         {`checked func G(ctx context.Context, in <-chan int) { for { select { case <-ctx.Done(): return; case x := <-in: } } }; checked func F(in <-chan int) { G(some(), in) }`, "may never come"},
		"done with another":      {`checked func G(a, b context.Context) requires ends(a) { <-b.Done() }; checked func F(a context.Context) requires ends(a) { G(a, some()) }`, "may never come"},
		"the wrong one ends":     {`checked func F(ctx context.Context) requires ends(ctx) { done := make(chan int); for until ended(done) { select { case <-ctx.Done(): case <-done: return } } }`, "may never come"},
		"both go on":             {`checked func F(a, b <-chan int) { for { select { case <-a: case <-b: } } }`, "nothing says what ends it"},
		"passed over in ensures": {`checked func F(a, b <-chan int) ensures !ended(a) { select { case <-a: case <-b: } }`, "what is ensured"},
		"done, but goes on":      {`checked func F(in, done <-chan int) requires true { for until ended(done) { select { case <-done: case x := <-in: } } }`, "no next round"},
		"back and forth":         {`checked func F(b bool) { i, j := 0, 0; for i < 5 && j < 5 { if b { i++; j = 0; b = false } else { j++; i = 0; b = true } } }`, "nothing says what ends it"},
		"back and forth, pure":   {`pure func F(b bool, i, j int) int { for i < 5 && j < 5 { if b { i++; j = 0; b = false } else { j++; i = 0; b = true } }; return i }`, "can't prove that this loop ends"},
		"sends for ever":         {`checked func F(out chan<- int) requires sends(out) { for { out <- 1 } }`, "nothing says what ends it"},
		"until in a pure func":   {`pure func F(n int) int { for n > 0 until ended(n) { n-- }; return n }`, "until is for a checked func"},
	} {
		if err := goCheck(polling + c.src); err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

var bare = regexp.MustCompile(` decreases [^{]*`)

// TestLoopsRandom writes loops that count, and runs those that are accepted.
func TestLoopsRandom(t *testing.T) {
	programs, seed := 1500, 1
	fmt.Sscan(os.Getenv("PROGRAMS"), &programs)
	fmt.Sscan(os.Getenv("SEED"), &seed)
	type loop struct {
		pure, text string
		ok, okPure bool
	}
	all := make([]loop, programs)
	each(programs, func(k int) {
		r := rand.New(rand.NewPCG(uint64(k+seed), 9))
		num := func() string { return oneOf(r, "i", "j", "n", "i", "j", "3", "0", "i + 1", "j - 1", "n - i") }
		compare := func() string { return num() + oneOf(r, " < ", " <= ", " > ", " >= ", " != ") + num() }
		var stmts func(depth int) string
		stmts = func(depth int) (out string) {
			for range 1 + r.IntN(3) {
				if depth > 0 && r.IntN(3) == 0 {
					out += "if " + oneOf(r, "b", "!b", compare()) + " { " + stmts(depth-1) + "}"
					if r.IntN(2) == 0 {
						out += " else { " + stmts(depth-1) + "}"
					}
					out += "; "
				} else {
					out += oneOf(r, "i++", "j--", "i++", "j--", "i--", "j++", "i = 0", "j = n", "b = !b", "i, j = j, i", "n--", "i += 2") + "; "
				}
			}
			if depth < 2 && r.IntN(6) == 0 {
				out += oneOf(r, "break; ", "continue; ")
			}
			return out
		}
		cond := compare()
		if r.IntN(2) == 0 {
			cond += oneOf(r, " && ", " && ", " || ") + compare()
		}
		if r.IntN(4) == 0 {
			cond += " decreases " + num()
		}
		text := "for " + cond + " { %s" + stmts(2) + "}; return i }"
		if r.IntN(3) == 0 { // one after the other, or inside
			text = "for " + compare() + " { %s" + stmts(1) + "for " + compare() + " { %[1]s" + stmts(1) + "}; " + stmts(0) + "}; return i }"
		}
		l := loop{text: text}
		_, _, err := process("t.cube", []byte("package main\ntrusted func tick()\nchecked func F(i, j, n int, b bool) int { "+fmt.Sprintf(text, "tick(); ")))
		l.ok = err == nil
		_, _, err = process("t.cube", []byte("package main\npure func F(i, j, n int, b bool) int { "+strings.ReplaceAll(strings.ReplaceAll(text, "%[1]s", ""), "%s", "")))
		l.okPure = err == nil
		all[k] = l
	})
	src, runs, accepted, pure := "package main\ntrusted func tick()\n", "", 0, 0
	for k, l := range all {
		if l.ok {
			accepted++
		}
		if l.okPure {
			pure++
		}
		if l.ok || l.okPure {
			src += fmt.Sprintf("func F%d(i, j, n int, b bool) int { %s\n", k, bare.ReplaceAllString(fmt.Sprintf(l.text, "tick(); "), ""))
			runs += fmt.Sprintf("try(%d, F%d)\n", k, k)
		}
	}
	src = strings.Replace(src, "trusted func tick()", `import "fmt"
var ticks int
func tick() { if ticks++; ticks > 100000 { panic("never ends") } }
func try(k int, f func(i, j, n int, b bool) int) {
	defer func() { if recover() != nil { fmt.Printf("ENDLESS %d\n", k) } }()
	for i := -2; i < 6; i++ { for j := -2; j < 6; j++ { for n := -2; n < 6; n += 2 { for _, b := range []bool{true, false} { ticks = 0; f(i, j, n, b) } } } }
}`, 1)
	file := filepath.Join(t.TempDir(), "main.go")
	if err := os.WriteFile(file, []byte(src+"func main() { "+runs+" }"), 0o644); err != nil {
		t.Fatal(err)
	}
	printed, err := exec.Command("go", "run", file).CombinedOutput()
	if err != nil {
		t.Fatalf("%v\n%.2000s", err, printed)
	}
	for k, l := range all {
		if strings.Contains(string(printed), fmt.Sprintf("ENDLESS %d\n", k)) {
			t.Errorf("accepted (checked %v, pure %v), but it never ends:\n%s", l.ok, l.okPure, l.text)
		}
	}
	if accepted < programs/20 || pure < programs/20 {
		t.Errorf("only %d and %d of %d accepted", accepted, pure, programs)
	}
	t.Logf("of %d loops, %d accepted in a checked func and %d in a pure one", programs, accepted, pure)
}
