package main

import (
	"fmt"
	"math/rand/v2"
	"regexp"
	"strings"
	"testing"
)

var counting = channelling + `checked func Work(todo <-chan int, out chan<- int) requires receives(todo) && sends(out) ensures drained(todo)
	ensures old(owed(out)) - owed(out) == old(coming(todo)) - coming(todo)
{ for x := range todo invariant old(owed(out)) - owed(out) == old(coming(todo)) - coming(todo) { out <- x } }
checked func Fill(n int, out chan<- int) requires 0 <= n && owns(out) && owed(out) == n { defer close(out); for i := range n invariant owed(out) == n - i { out <- i } }
checked func One(out chan<- int) requires sends(out) ensures owed(out) == old(owed(out)) - 1 { out <- 1 }
checked func Get2(in <-chan int) requires receives(in) ensures coming(in) == old(coming(in)) - 2 || drained(in) { if x, ok := <-in; ok { if y, ok := <-in; ok { } } }
checked func Plain(in <-chan int) { <-in }
checked func Drain(in <-chan int) int requires owns(<-in) ensures result == old(coming(in)) { got := 0; for range in invariant got + coming(in) == old(coming(in)) { got++ }; return got }
checked func Gen(n int) <-chan int requires 0 <= n ensures owns(<-result) && coming(result) == n { out := make(chan int); promise owed(out) == n; go Fill(n, out); return out }
pure type Parcel struct { C <-chan int }
`

const promised = `out := make(chan int, 9); promise owed(out) == n; `

// erased is what is left in the Go of statements that the checker accepts.
func erased(src string) string {
	src = promises.ReplaceAllString(src, "; ")
	src = named.ReplaceAllString(src, "for $1 := range $2 { _ = $1; ")
	return invariants.ReplaceAllString(src, "")
}

var (
	promises   = regexp.MustCompile(`; promise [^;]*; `)
	named      = regexp.MustCompile(`for (\w+) := range (\w+) invariant [^{]*\{`)
	invariants = regexp.MustCompile(`invariant [^{]*`)
)

func TestCounts(t *testing.T) {
	const wg = "var wg sync.WaitGroup; "
	for name, src := range map[string]string{
		"count":                  `checked func F(n int) int requires 0 <= n ensures result == n { return Drain(Gen(n)) }`,
		"no ok needed":           `checked func F(n int) requires 0 <= n { out := make(chan *Job); promise owed(out) == n; go func() { defer close(out); for i := range n invariant owed(out) == n - i { out <- &Job{N: i} } }(); for i := range n invariant coming(out) == n - i { j := <-out; j.N = 1 } }`,
		"one by one":             `checked func F() { out := make(chan *Job, 2); promise owed(out) == 2; out <- &Job{N: 1}; out <- &Job{N: 1}; close(out); a := <-out; b := <-out; a.N = b.N }`,
		"a goroutine each":       `checked func F(n int) int requires 0 <= n ensures result == n { ` + promised + wg + `for i := range n invariant owed(out) == n - i { wg.Go(func() { out <- 1 }) }; go func() { wg.Wait(); close(out) }(); return Drain(out) }`,
		"a call each":            `checked func F(n int) { ` + promised + wg + `for i := range n invariant owed(out) == n - i { wg.Go(func() { One(out) }) }; wg.Wait(); if 0 <= n { close(out) } }`,
		"pool":                   `checked func F(n, w int) int requires 0 <= n && 1 <= w ensures result == n { todo := Gen(n); ` + promised + wg + `for range w invariant owed(out) == coming(todo) { wg.Go(func() { Work(todo, out) }) }; go func() { wg.Wait(); close(out) }(); return Drain(out) }`,
		"two workers":            `checked func F(n int) int requires 0 <= n ensures result == n { todo := Gen(n); ` + promised + wg + `wg.Go(func() { Work(todo, out) }); wg.Go(func() { Work(todo, out) }); go func() { wg.Wait(); close(out) }(); return Drain(out) }`,
		"pool in place":          `checked func F(n int) int requires 0 <= n ensures result == n { todo := Gen(n); ` + promised + wg + `for range 3 invariant owed(out) == coming(todo) { wg.Go(func() { for x := range todo invariant owed(out) == coming(todo) { out <- x } }) }; go func() { wg.Wait(); close(out) }(); return Drain(out) }`,
		"alias":                  `checked func F(n int) int requires 0 <= n ensures result == n { ` + promised + `also := out; go Fill(n, also); return Drain(also) }`,
		"for sending only":       `checked func F(n int, b *Topic) requires 0 <= n { ` + promised + `var o chan<- int; o = out; go Fill(n, o); Drain(out) }`,
		"select":                 `checked func F(n int, done <-chan struct{}) requires 0 <= n { in := Gen(n); got := 0; for invariant got + coming(in) == n { select { case x, ok := <-in: if !ok { assert got == n; return }; got++; case <-done: return } } }`,
		"consumer goroutine":     `checked func F(n int) requires 0 <= n { ` + promised + wg + `wg.Go(func() { for range out { } }); for i := range n invariant owed(out) == n - i { out <- i }; close(out); wg.Wait(); assert coming(out) == 0 }`,
		"give up counting":       `checked func F(n int) { ` + promised + `for { if x := <-out; x > 3 { return } } }`,
		"unrelated loop":         `checked func F(n int) requires 0 <= n { in := Gen(n); x := 0; for i := range 9 { x += i }; for x > 0 { x-- }; assert coming(in) == n }`,
		"call in a loop":         `checked func F(n int) requires 0 <= n { ` + promised + `for i := range n invariant owed(out) == n - i { One(out) }; close(out) }`,
		"a variable named so":    `checked func F(promise int) int { owed := promise; coming := owed; promise = coming; return promise }`,
		"nil check":              `checked func F(n int) requires 0 <= n { in := Gen(n); if in == nil { return }; assert coming(in) == n }`,
		"promise what is coming": `checked func F(n int) requires 0 <= n { in := Gen(n); out := make(chan int); promise owed(out) == coming(in); go func() { for x := range in invariant owed(out) == coming(in) { out <- x } }() }`,
		"a stage":                `checked func F(in <-chan int) <-chan int requires owns(<-in) ensures owns(<-result) && coming(result) == old(coming(in)) { out := make(chan int); promise owed(out) == coming(in); go Pump(in, out); return out }; checked func Pump(in <-chan int, out chan<- int) requires owns(<-in) && owns(out) && owed(out) == coming(in) { defer close(out); for x := range in invariant owed(out) == coming(in) { out <- x } }`,
	} {
		if hangsToo(t, counting+src, name, "give up counting", "unrelated loop", "call in a loop", "nil check", "a call each", "select", "promise what is coming") {
			continue
		}
		if err := goCheck(counting + src); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestCountsReject(t *testing.T) {
	const wg = "var wg sync.WaitGroup; "
	for name, c := range map[string]struct{ src, want string }{
		"one short":                {`checked func F(n int) requires 0 <= n { ` + promised + `for i := range n invariant owed(out) == n - i { if i > 0 { out <- i } }; close(out) }`, "keeps this invariant"},
		"none":                     {`checked func F(n int) { ` + promised + `close(out) }`, "owed(out) == 0"},
		"none, deferred":           {`checked func F(n int) { ` + promised + `defer close(out); if n == 3 { return }; for i := range n invariant owed(out) == n - i { out <- i } }`, "owed(out) == 0"},
		"one too many":             {`checked func F() { out := make(chan int, 9); promise owed(out) == 1; out <- 1; out <- 1; close(out) }`, "owed(out) == 0"},
		"no invariant":             {`checked func F(n int) requires 0 <= n { ` + promised + `for i := range n { out <- i }; close(out) }`, "owed(out) in the loop"},
		"receive one more":         {`checked func F() { out := make(chan *Job, 2); promise owed(out) == 1; out <- &Job{N: 1}; close(out); a := <-out; b := <-out; a.N = b.N }`, "nil here"},
		"count one too many":       {`checked func F(n int) int requires 0 <= n ensures result == n + 1 { return Drain(Gen(n)) }`, "what is ensured"},
		"leave early":              {`checked func F(n int) int requires 0 <= n ensures result == n { got := 0; in := Gen(n); for range in invariant got + coming(in) == n { got++; if got > 5 { break } }; return got }`, "what is ensured"},
		"no workers":               {`checked func F(n, w int) requires 0 <= n { todo := Gen(n); ` + promised + wg + `for range w invariant owed(out) == coming(todo) { wg.Go(func() { Work(todo, out) }) }; go func() { wg.Wait(); close(out) }() }`, "owed(out) == 0"},
		"maybe no workers":         {`checked func F(n, w int, b bool) requires 0 <= n && 1 <= w { todo := Gen(n); ` + promised + wg + `for range w invariant owed(out) == coming(todo) { if b { wg.Go(func() { Work(todo, out) }) } }; go func() { wg.Wait(); close(out) }() }`, "owed(out) == 0"},
		"left the loop":            {`checked func F(n, w int, b bool) requires 0 <= n && 1 <= w { todo := Gen(n); ` + promised + wg + `for range w invariant owed(out) == coming(todo) { if b { break }; wg.Go(func() { Work(todo, out) }) }; go func() { wg.Wait(); close(out) }() }`, "owed(out) == 0"},
		"lazy worker":              {`checked func F(n int) requires 0 <= n { todo := Gen(n); ` + promised + wg + `for range 3 invariant owed(out) == coming(todo) { wg.Go(func() { for x := range todo { if x > 0 { out <- x } } }) }; go func() { wg.Wait(); close(out) }() }`, "keeps this invariant"},
		"worker that may not send": {`checked func F(n int) requires 0 <= n { todo := Gen(n); ` + promised + wg + `for range 3 invariant owed(out) == coming(todo) { wg.Go(func() { if x, ok := <-todo; ok { if x > 0 { out <- x } } }) } }`, "keeps this invariant"},
		"worker that stops":        {`checked func F(n int) requires 0 <= n { todo := Gen(n); ` + promised + wg + `for range 3 invariant owed(out) == coming(todo) { wg.Go(func() { for x := range todo invariant owed(out) == coming(todo) { out <- x; if x > 3 { return } } }) }; go func() { wg.Wait(); close(out) }() }`, "owed(out) == 0"},
		"main takes one":           {`checked func F(n int) requires 0 <= n { todo := Gen(n); ` + promised + wg + `for range 3 invariant owed(out) == coming(todo) { wg.Go(func() { Work(todo, out) }) }; <-todo; go func() { wg.Wait(); close(out) }() }`, "owed(out) == 0"},
		"main takes one later":     {`checked func F(n int) requires 0 <= n { todo := Gen(n); ` + promised + wg + `for range 3 invariant owed(out) == coming(todo) { wg.Go(func() { Work(todo, out) }) }; go func() { wg.Wait(); close(out) }(); <-todo }`, "counts what comes"},
		"before the others":        {`checked func F(n int) requires 0 <= n { in := Gen(n); ` + wg + `wg.Go(func() { <-in }); got := 0; for range in invariant got + coming(in) == n { got++ }; assert got == n; wg.Wait() }`, ""},
		"others are still there":   {`checked func F(n int) requires 0 <= n { in := Gen(n); go Get2(in); for range in { }; assert coming(in) == 0 }`, "coming(in)"},
		"a loan proves nothing":    {`checked func F(in <-chan int) requires receives(in) { for range in { }; assert coming(in) == 0 }`, "coming(in)"},
		"a goroutine alone":        {`checked func F(n int) requires 0 <= n { in := Gen(n); go func() { for range in { }; assert coming(in) == 0 }(); <-in }`, "coming(in)"},
		"to a func that can't":     {`checked func F(n int) requires 0 <= n { in := Gen(n); Plain(in) }`, "requires needs receives(in)"},
		"to a goroutine":           {`checked func F(n int) requires 0 <= n { in := Gen(n); go Plain(in) }`, "requires needs receives(in)"},
		"after it's gone":          {`checked func F(n int) requires 0 <= n { in := Gen(n); go Drain(in); Plain(in) }`, "requires needs receives(in)"},
		"in a struct":              {`checked func F(n int) requires 0 <= n { in := Gen(n); b := Parcel{in}; <-b.C }`, "not put away"},
		"in a slice":               {`checked func F(n int) requires 0 <= n { in := Gen(n); b := []<-chan int{in}; <-b[0] }`, "not put away"},
		"in a field":               {`checked func F(n int, b *Parcel) requires 0 <= n && owns(b) { in := Gen(n); b.C = in }`, "not put away"},
		"over a channel":           {`checked func F(n int, o chan<- <-chan int) requires 0 <= n && sends(o) { in := Gen(n); o <- in }`, "not put away"},
		"in a func":                {`pure func Id[A any](x A) A { return x }; checked func F(n int) requires 0 <= n { in := Gen(n); x := Id(in); <-x }`, "not put away"},
		"in a func literal":        {`checked func F(n int) requires 0 <= n { in := Gen(n); f := func(k int) <-chan int { return in } }`, "maybe nobody does"},
		"returned":                 {`checked func F(n int) <-chan int requires 0 <= n { in := Gen(n); return in }`, "wouldn't know"},
		"returned twice":           {`checked func F(n int) (a, b <-chan int) requires 0 <= n ensures owns(<-a) { in := Gen(n); return in, in }`, "wouldn't know"},
		"returned a loan":          {`checked func F(in <-chan int) <-chan int requires receives(in) { return in }`, "wouldn't know"},
		"returned from a call":     {`checked func F(n int) <-chan int requires 0 <= n { return Gen(n) }`, "wouldn't know"},
		"two names in a call":      {`checked func Duo(a, b <-chan int) requires receives(a) && receives(b) ensures coming(a) == old(coming(a)) - 1 && coming(b) == old(coming(b)) { }; checked func F(n int) requires 0 <= n { in := Gen(n); Duo(in, in) }`, ""},
		"twice in a call":          {`checked func Duo(a, b <-chan int) requires receives(a) && receives(b) { }; checked func F(n int) requires 0 <= n { in := Gen(n); Duo(in, in) }`, "already uses"},
		"twice, to send":           {`checked func Duo(a, b chan<- int) requires sends(a) && sends(b) { }; checked func F(n int) { ` + promised + `Duo(out, out) }`, "already uses"},
		"one of two names":         {`checked func Duo(a, b <-chan int) requires receives(a) { <-b }; checked func F(n int) requires 0 <= n { in := Gen(n); Duo(in, in) }`, "requires needs receives(b)"},
		"only maybe":               {`checked func May(a <-chan int, b bool) requires b || receives(a) { if b { return }; <-a }; checked func F(n int, b bool) requires 0 <= n { in := Gen(n); May(in, b) }`, "requires needs"},
		"changed in a loop":        {`checked func F(n int, o <-chan int) requires 0 <= n { in := Gen(n); for range 3 { <-in; in = o } }`, "this loop changes in"},
		"put in a loop variable":   {`checked func F(n int, o <-chan int) requires 0 <= n { in := Gen(n); for range 3 { <-o; o = in } }`, "this loop changes o"},
		"new in a loop variable":   {`checked func F(n int, o <-chan int) requires 0 <= n { for range 3 { <-o; o = Gen(n) } }`, "this loop changes o"},
		"close without knowing":    {`checked func F(n int) { ` + promised + `Finish(out) }`, "promise to keep"},
		"send without telling":     {`checked func F() { out := make(chan int, 9); promise owed(out) == 1; Emit(out, 1); close(out) }`, "after Emit"},
		"promise too late":         {`checked func F(n int) { out := make(chan int, 9); x := out; promise owed(out) == n; <-x }`, "right after the line"},
		"promise for another":      {`checked func F(n int, in chan int) requires owns(in) { out := make(chan int, 9); promise owed(in) == n }`, "right after the line"},
		"promise twice":            {`checked func F(n int) { ` + promised + `promise owed(out) == 3 }`, "right after the line"},
		"promise something else":   {`checked func F(n int) { out := make(chan int, 9); promise n == 3 }`, "write promise owed(ch) == n"},
		"promise no number":        {`checked func F(n int) { out := make(chan int, 9); promise owed(out) == true }`, ""},
		"owed by nobody":           {`checked func F() { out := make(chan int, 9); assert owed(out) == 0 }`, "nobody said"},
		"owed without a right":     {`checked func F(out chan int) { assert owed(out) == 0 }`, "is a count of whoever"},
		"coming without a right":   {`checked func F(in <-chan int) { assert coming(in) == 0 }`, "is a count of whoever"},
		"used in the program":      {`checked func F(out chan int) int requires sends(out) && owed(out) == 3 { x := owed(out); return x }`, "only makes sense in"},
		"in a pure func":           {`pure func F(out chan int) int ensures result == owed(out) { return 1 }`, "only makes sense in"},
		"ensures a loan":           {`checked func F(in <-chan int) preserves receives(in) { }`, "goes back by itself"},
		"receive from the wrong":   {`checked func F(in chan<- int) requires receives(in) { }`, "is about receiving"},
		"counts nothing":           {`checked func F(in chan int) { Drain(in) }`, "nobody counts what comes"},
		"sender that leaves":       {`checked func F() { out := make(chan int, 9); promise owed(out) == 1; go One(out); close(out) }`, "may still send"},
		"worker that leaves":       {`checked func F() { out := make(chan int, 9); promise owed(out) == 2; ` + wg + `for i := range 2 invariant owed(out) == 2 - i { wg.Go(func() { go One(out) }) }; wg.Wait(); close(out) }`, "leaves another goroutine running"},
		"receiver that leaves":     {`checked func F(n int) requires 0 <= n { in := Gen(n); ` + wg + `for range 2 { wg.Go(func() { go Get2(in) }) }; wg.Wait() }`, "receives from in"},
		"never, so anything":       {`checked func F() { out := make(chan int, 9); promise owed(out) == 5; ` + wg + `wg.Go(func() { for { out <- 1 } }); assert 1 == 2 }`, "can't prove this"},
		"never ends, so anything":  {`checked func Forever(out chan<- int) requires sends(out) ensures owed(out) == 7 && 1 == 2 { for { out <- 1 } }; checked func F() { out := make(chan int, 9); promise owed(out) == 5; ` + wg + `wg.Go(func() { Forever(out) }); assert 1 == 2 }`, "can't prove this"},
		"zero may be a value":      {`checked func F(in <-chan int) requires owns(<-in) { x := <-in; if x == 0 { assert coming(in) == 0 } }`, "can't prove"},
		"half of a promise in":     {`pure type Rep struct { C chan int } requires owns(C); checked func F(o chan<- *Rep) requires sends(o) { c := make(chan int, 1); promise owed(c) == 1; o <- &Rep{c} }`, "not put away"},
	} {
		restore := neverEnds(t, counting+c.src, name, "never, so anything", "never ends, so anything")
		err := goCheck(counting + c.src)
		restore()
		if err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		} else {
			t.Logf("refused %s: %v", name, err)
		}
	}
}

// TestCountsRandom is TestChannelsRandom for channels with a promise. A count that is wrong
// shows as a nil that was used, a close that crashes, or a loop that counts something else
// than what was proved.
func TestCountsRandom(t *testing.T) {
	racingPrograms{
		start: "in := make(chan *Job, 40); promise owed(in) == 3; out := make(chan *Job, 40); promise owed(out) == 3; var wg sync.WaitGroup; ",
		used:  "in, out",
		header: `package main
import "sync"
pure type Job struct { N int }
trusted func must(a, b int) requires a == b
trusted func use(n int)
trusted func use2() bool
checked func Work(in <-chan *Job, out chan<- *Job) requires receives(in) && sends(out) ensures drained(in)
	ensures old(owed(out)) - owed(out) == old(coming(in)) - coming(in)
{ for x := range in invariant old(owed(out)) - owed(out) == old(coming(in)) - coming(in) { out <- x } }
checked func Fill(n int, out chan<- *Job) requires 0 <= n && owns(out) && owed(out) == n { defer close(out); for i := range n invariant owed(out) == n - i { out <- &Job{i} } }
checked func One(out chan<- *Job) requires sends(out) ensures owed(out) == old(owed(out)) - 1 { out <- &Job{1} }
checked func Some(in <-chan *Job) requires receives(in) { if x := <-in; x != nil { use(x.N) } }
checked func Move(in <-chan *Job, out chan<- *Job) requires receives(in) && sends(out) ensures owed(out) - old(owed(out)) == coming(in) - old(coming(in)) { if x, ok := <-in; ok { out <- x } }
checked func Drain(in <-chan *Job) int requires owns(<-in) ensures result == old(coming(in)) { got := 0; for range in invariant got + coming(in) == old(coming(in)) { got++ }; return got }
`,
		stmt: countStep,
	}.run(t)
}

// countStep gives a part of a pipeline, more or less in the right order: something that
// sends, workers, something that closes, and something that counts. Without that, nearly all
// programs would only wait.
func countStep(r *rand.Rand, step int) string {
	pick := func(from ...string) string { return from[r.IntN(len(from))] }
	if r.IntN(7) == 0 {
		return countStmt(r, 1)
	}
	n := pick("2", "3", "3", "3")
	also := pick("", "", "", " - 1", " + 1")
	per := "for x := range in invariant owed(out) == coming(in)" + pick("", "", also) + " { " + pick("out <- x", "out <- x", "One(out)", "n := x.N; out <- x; if n > 1 { return }", "if x.N > 0 { out <- x }", "out <- x; One(out)") + " }"
	work := pick("Work(in, out)", per, per, "Move(in, out)", "Some(in); One(out)", "One(out)")
	switch {
	case step < 3:
		fill := "for i := range " + n + " invariant owed(in) == " + n + " - i { " + pick("in <- &Job{i}", "in <- &Job{i}", "One(in)", "if i > 0 { in <- &Job{i} }") + " }"
		return pick("go Fill("+n+", in)", "Fill("+n+", in)", fill+"; close(in)", "go func() { "+fill+"; close(in) }()", "go func() { defer close(in); "+fill+" }()",
			"in <- &Job{1}; in <- &Job{2}; in <- &Job{3}; close(in)", "in <- &Job{1}; in <- &Job{2}; close(in)", "in <- &Job{1}")
	case step < 7:
		from := pick("wg.Go(func() { "+work+" })", "if len(\"a\") == 1 { wg.Go(func() { "+work+" }) }", "if use2() { wg.Go(func() { "+work+" }) }")
		return pick(from, "for range "+n+" invariant owed(out) == coming(in)"+also+" { "+from+" }",
			"for i := range "+n+" invariant owed(out) == 3 - i { wg.Go(func() { "+work+" }) }", work, "go func() { "+work+" }()")
	case step < 9:
		return pick("go func() { wg.Wait(); close(out) }()", "wg.Wait(); close(out)", "wg.Wait()", "go func() { close(out); wg.Wait() }()", "close(out)", "go func() { "+work+"; close(out) }()")
	}
	ch := pick("in", "out", "out", "out")
	return pick("must(Drain("+ch+"), "+n+")", "if x := <-"+ch+"; true { use(x.N) }",
		"for i := range "+n+" invariant coming("+ch+") == "+n+" - i { x := <-"+ch+"; use(x.N + i) }",
		"if got := 0; true { for range "+ch+" invariant got + coming("+ch+") == "+n+" { got++ }; must(got, "+n+") }", "wg.Wait()")
}

func countStmt(r *rand.Rand, depth int) string {
	pick := func(from ...string) string { return from[r.IntN(len(from))] }
	ch, n := pick("in", "in", "out"), pick("1", "2", "3", "3")
	also := pick("", "", "", "", " - 1", " + 1", " - 2")
	inv := pick("", "invariant owed(out) == coming(in)"+also+" ", "invariant owed(out) == coming(in)"+also+" ")
	inner := func() string {
		s := countStmt(r, depth+1)
		if r.IntN(2) == 0 {
			s += "; " + countStmt(r, depth+1)
		}
		return s
	}
	kinds := 25
	if depth > 0 {
		kinds = 14
	}
	if depth > 1 {
		kinds = 8
	}
	switch r.IntN(kinds) {
	case 0, 1:
		return ch + " <- &Job{1}"
	case 2:
		return "close(" + ch + ")"
	case 3:
		return fmt.Sprintf("if x := <-%s; true { use(x.N) }", ch)
	case 4:
		return pick("One("+ch+")", "Some("+ch+")", "Move(in, out)", "Work(in, out)")
	case 5:
		return "if x, ok := <-in; ok { out <- x }"
	case 6:
		return fmt.Sprintf("if x, ok := <-%s; ok { use(x.N) } else { %s }", ch, pick("close("+ch+")", "return", "out <- &Job{1}"))
	case 7:
		return fmt.Sprintf("select { case %s <- &Job{2}: default: }", ch)
	case 8, 9:
		return fmt.Sprintf("for x := range in %s{ %s }", inv, pick("out <- x", "out <- x", "n := x.N; out <- x; if n > 1 { return }", "if x.N > 1 { out <- x }"))
	case 10, 11:
		return fmt.Sprintf("for i := range %s invariant owed(%s) == %s - i { %s <- &Job{i} }", n, ch, n, ch)
	case 12:
		return fmt.Sprintf("for i := range %s invariant coming(%s) == %s - i { x := <-%s; use(x.N + i) }", n, ch, n, ch)
	case 13:
		return pick("must(Drain("+ch+"), "+n+")", "Fill("+n+", "+ch+")")
	case 14, 15:
		return "wg.Go(func() { " + inner() + " })"
	case 16:
		return "go func() { " + inner() + " }()"
	case 17, 18:
		return fmt.Sprintf("for range %s %s{ wg.Go(func() { %s }) }", n, inv, pick("Work(in, out)", "Move(in, out)", inner()))
	case 19:
		return "wg.Wait()"
	case 20:
		return "go func() { wg.Wait(); " + pick("close(out)", inner()) + " }()"
	case 21:
		return "go func() { wg.Wait(); close(" + ch + ") }()"
	case 22:
		return fmt.Sprintf("for i := range %s %s{ if i > 0 { wg.Go(func() { Work(in, out) }) } }", n, inv)
	case 23:
		return fmt.Sprintf("if got := 0; true { for range %s invariant got + coming(%s) == %s { got++ }; must(got, %s) }", ch, ch, n, n)
	}
	return fmt.Sprintf("for range 2 %s{ %s }", inv, inner())
}
