package main

import (
	"strings"
	"testing"
)

const closuresGo = `package p
import ("fmt"; "sync"; "time")
pure type Box struct { N int; Name string; F func(int) }
pure type C struct { mu sync.Mutex; n int }
checked func adder() func(int) int ensures owns(result) { sum := 0; return func(x int) int { sum += x; return sum } }
checked func each(n int, f func(int)) requires calls(f) { for i := 0; i < n; i++ { f(i) } }
checked func eachB(b *Box, f func(int)) requires calls(f) preserves owns(b) { b.N = 3; f(1); assert b.N == 3 }
checked func both(f, g func(int)) requires calls(f) && calls(g) { f(1); g(1) }
pure func app(f func(int) int) int { return f(1) }
checked func capp(f func(int) int) ensures f(1) == f(1) { }
trusted func pic(f func(dx, dy int) []int) requires calls(f, func(dx, dy int) bool { return 0 <= dx && 0 <= dy })
trusted func keepIt(f func(int))
checked func mk(n int) []int requires 0 <= n { return make([]int, n) }
checked func mk2(n, m int) []int requires 0 <= n { return make([]int, n) }
checked func mk3(n, m int) []int requires 5 <= n { return make([]int, n) }
checked func fill(xs []int, f func(int)) requires calls(f) preserves owns(xs) { f(1) }
checked func look(xs []int, f func(int)) requires calls(f) && reads(xs) { f(1) }
`

// TestClosures has funcs that are values, and may change what is around them.
func TestClosures(t *testing.T) {
	for _, src := range []string{
		`checked func F() { pic(mk2) }`,
		`checked func F() { keepIt(func(i int) { fmt.Println(i) }) }`,
		`checked func F(c *C) requires shared(c) { keepIt(func(i int) { c.mu.Lock(); c.n += i; c.mu.Unlock() }) }`,
		`checked func F() { b := &Box{F: func(i int) { fmt.Println(i) }}; b.F(3) }`,
		`checked func F() { a := adder(); x := a(1); x = a(2); fmt.Println(x) }`,
		`checked func F() { n := 0; f := func() { n++ }; defer f(); f(); assert n == 1 }`,
		`checked func F() (n int) ensures n == 2 { f := func() { n++ }; defer f(); f(); return n }`,
		`checked func F() { xs := []int{1, 2}; f := func(i int) { xs[0] = i }; f(3); assert xs[0] == 3 }`,
		`checked func F() { f := func(a, b int) (s, d int) { s = a + b; d = a - b; return }; s, d := f(3, 1); assert s == 4 && d == 2 }`,
		`checked func F() { f := func(a int) int { for i := 0; i < 3; i++ { a++ }; return a }; fmt.Println(f(1)) }`,
		`checked func F() { b := &Box{}; each(3, func(i int) { b.N++ }); assert b.Name == "" }`,
		`checked func F(f func() error) error requires calls(f) { return f() }`,
		`checked func F(f func() error) error requires calls(f) { if err := f(); err != nil { return err }; return nil }`,
		`checked func F() { a := adder(); each(3, func(i int) { a(i) }); a(3) }`,
		`checked func F(b *Box) preserves owns(b) { if b.F != nil { b.F(1) } }`,
		`checked func F() { a := adder(); keepIt(func(i int) { fmt.Println(i) }); fmt.Println(a(1)) }`,
		`checked func F(c *C) requires shared(c) { keepIt(func(i int) { c.mu.Lock(); defer c.mu.Unlock(); c.n += i }); c.mu.Lock(); c.n++; c.mu.Unlock() }`,
		`checked func F(f func(int)) requires calls(f) { var wg sync.WaitGroup; wg.Go(func() { f(1) }); wg.Wait() }`,
		`checked func F(f func(int)) requires f != nil { keepIt(f); f(1) }`,
		`pure type P struct { F func(int) int; G func(int) error }; checked func F() { p := &P{F: func(x int) int { fmt.Println(x); return x }}; if p.G != nil { err := p.G(1); fmt.Println(err) } }`,
		`checked func F() func(int) int ensures owns(result) { sum := 0; defer fmt.Println(sum); g := func(x int) int { sum += x; return sum }; return g }`,
	} {
		_, out, err := process("t.cube", []byte(closuresGo+src))
		if err == nil {
			err = typeCheck(append(out, "\nfunc pic(func(dx, dy int) []int) { }\nfunc keepIt(func(int)) { }\nvar _ = fmt.Sprint\nvar _ time.Duration"...))
		}
		if err != nil && !unused(err) {
			t.Errorf("%s\n%v", src, err)
		}
	}
}

func TestClosuresReject(t *testing.T) {
	for _, c := range [][2]string{
		{`checked func F() { pic(mk3) }`, `can't prove what mk3 requires`},
		{`checked func F() func(int) int { sum := 0; return func(x int) int { sum += x; return sum } }`, `this func has variables of its own, so only one can have it.`},
		{`checked func F() func(int) int ensures owns(result) { sum := 0; f := func(x int) int { sum += x; return sum }; sum = 3; return f }`, `this func is kept, and may run at any time. It changes sum,`},
		{`checked func F() { a := adder(); b := a; b(1) }`, `this func has variables of its own, so only one can have it.`},
		{`checked func F() { a := adder(); x := a(1); assert x == 1 }`, `can't prove this`},
		{`checked func F() { a := adder(); x := a(1); y := a(1); assert x == y }`, `can't prove this`},
		{`checked func F() { a := adder(); app(a) }`, `this func has variables of its own, so only one can have it.`},
		{`checked func F() { a := adder(); capp(a) }`, `this func has variables of its own, so only one can have it.`},
		{`checked func F() { a := adder(); go func() { a(1) }(); a(2) }`, `possible race: this func has variables of its own, and someb`},
		{`checked func F() { a := adder(); keepIt(func(i int) { a(i) }) }`, `possible race: this func has variables of its own, and someb`},
		{`checked func F() { n := 0; keepIt(func(i int) { n = i }); assert n == 0 }`, `this func is kept, and may run at any time. It changes n, wh`},
		{`checked func F() { n := 0; keepIt(func(i int) { n = i }); keepIt(func(i int) { n = 2 }) }`, `this func is kept, and may run at any time. It changes n, wh`},
		{`checked func F() { b := &Box{}; keepIt(func(i int) { b.N = i }) }`, `can't prove that b may be written to here`},
		{`checked func F(c *C) requires shared(c) { keepIt(func(i int) { c.n += i }) }`, `possible race: can't prove that c may be written to here`},
		{`checked func F(c *C) requires shared(c) { keepIt(func(i int) { c.mu.Lock() }) }`, `c.mu is still locked here, since it was locked on line 18. N`},
		{`checked func F() { n := 0; each(3, func(i int) { n = i }); assert n == 0 }`, `can't prove this`},
		{`checked func F() { b := &Box{N: 1}; each(3, func(i int) { b.N++ }); assert b.N == 1 }`, `can't prove this`},
		{`checked func F() { b := &Box{N: 1}; eachB(b, func(i int) { b.N++ }) }`, `eachB gets b, and this func uses it too while eachB runs`},
		{`checked func F() { xs := []int{1}; fill(xs, func(i int) { xs[0] = 1 }) }`, `fill gets xs, and this func uses it too while fill runs`},
		{`checked func F() { xs := []int{1}; fill(xs, func(i int) { fmt.Println(xs[0]) }) }`, `fill gets xs, and this func uses it too while fill runs`},
		{`checked func F() { xs := []int{1}; look(xs, func(i int) { xs[0] = 2 }) }`, `look gets xs, and this func uses it too while look runs`},
		{`checked func F() { b := &Box{F: func(i int) { fmt.Println(i) }}; f := b.F; fmt.Println(f); b.F = adder }`, `adder can change memory, so give the call a line of its own:`},
		{`checked func F() { a := adder(); b := &Box{F: func(i int) { a(i) }} }`, `possible race: this func has variables of its own, and someb`},
		{`checked func F(f func(int) int) int { return f(1) }; checked func G() { F(func(i int) int { fmt.Println(i); return i }) }`, `F takes f for a pure func, and this isn't one. If it's only`},
		{`checked func F(f func(int) int) func(int) int requires calls(f) { return f }`, `the caller only lent this func, because the contract says ca`},
		{`checked func F(f func(int) int) func(int) int requires calls(f) ensures owns(result) { return f }`, `can't prove what is ensured here: owns(f)`},
		{`checked func F(f func(int)) requires calls(f) { keepIt(f) }`, `the caller only lent this func, because the contract says ca`},
		{`checked func F(f func(int)) requires calls(f) { go func() { f(1) }() }`, `the caller only lent f until this func returns, and nobody w`},
		{`checked func F(f func(int)) requires calls(f) { b := &Box{F: f} }`, `the caller only lent this func, because the contract says ca`},
		{`checked func F() { b := &Box{}; b.F(1) }`, `can't prove that this func isn't nil`},
		{`checked func F() { ch := make(chan int); keepIt(func(i int) { ch <- i }); <-ch }`, `possible panic: can't prove that ch is still open here`},
		{`checked func F() { ch := make(chan int); keepIt(func(i int) { ch <- i }) }`, `possible panic: can't prove that ch is still open here`},
		{`checked func F() { n := 0; f := func() { n++ }; f(); assert n == 0 }`, `can't prove this`},
		{`checked func F() { n := 0; f := func() int { n++; return n }; fmt.Println(n, f()) }`, `f can change memory, so give the call a line of its own: x :`},
		{`checked func F() { xs := []int{1}; f := func() { xs[0] = 2 }; ys := L2{xs}; f(); assert ys.X[0] == 1 }; pure type L2 struct { X []int }`, `can't write to xs any more, because it's used as a value on`},
		{`checked func F() { xs := []int{1}; defer func() { xs[0] = 2 }(); ys := L2{xs}; fmt.Println(ys) }; pure type L2 struct { X []int }`, `can't write to xs any more, because it's used as a value on`},
		{`checked func F() { a := adder(); var fs []func(int) int; fs = append(fs, a); fs = append(fs, a) }`, `this func has variables of its own, so only one can have it.`},
		{`checked func F() (func(int) int, func(int) int) ensures owns(result) && owns(result2) { a := adder(); return a, a }`, `can't prove what is ensured here: owns(a)`},
		{`checked func F() { time.Sleep(1); f := func(x int) int { return x }; assert f(1) == 2 }`, `can't prove this`},
		{`checked func F() { n := 0; for i := 0; i < 3; i++ { f := func() { n++ }; f() }; assert n == 0 }`, `can't prove this`},
		{`checked func F() { f := func() { for { } }; f() }`, `this loop may never end, because nothing says what ends it`},
		{`pure type P struct { F func(int) int }; pure func ap(p P) int { return p.F(1) }; checked func F() { p := P{F: func(x int) int { fmt.Println(x); return x }}; assert ap(p) == ap(p) }`, `this calls a func from a field, and takes it for a pure one.`},
		{`checked func F() { var a func(int) int; for i := 0; i < 3; i++ { a = adder() }; go func() { a(1) }(); a(2) }`, `a changes, so a func literal can't use it (copy it to a new`},
		{`checked func F() { n := 0; keepIt(func(i int) { n += i }) }`, `this func has variables of its own, so only one can have it.`},
		{`checked func F() { n := 0; b := &Box{F: func(i int) { n += i }}; b.F(1) }`, `this func has variables of its own, so only one can have it.`},
		{`checked func F() func(int) { n := 0; f := func(i int) { n += i }; b := Box{F: f}; return b.F }`, `this func has variables of its own, so only one can have it.`},
		{`checked func F() Box { n := 0; return Box{F: func(i int) { n += i }} }`, `this func has variables of its own, so only one can have it.`},
		{`checked func F() func(int) { n := 0; f := func(i int) { n += i }; return func(j int) { f(j) } }`, `a func literal can't change n, which belongs to the function`},
		{`checked func F(c *C) requires shared(c) { f := func(i int) { c.mu.Lock(); c.n += i; c.mu.Unlock() }; b := &Box{F: f}; c.mu.Lock(); b.F(1); c.mu.Unlock() }`, `possible deadlock: these can all wait for each other`},
		{`checked func F(c *C) requires shared(c) { each(1, func(i int) { c.mu.Lock(); c.n += i; c.mu.Unlock() }) }; checked func G(c *C, f func(int)) requires shared(c) && calls(f) { c.mu.Lock(); f(1); c.mu.Unlock() }`, `possible deadlock: these can all wait for each other`},
		{`checked func F() { ch := make(chan int); keepIt(func(i int) { v := <-ch; fmt.Println(v) }) }`, `possible deadlock: this waits for something from a channel,`},
		{`checked func wait1(ch <-chan int) { v := <-ch; fmt.Println(v) }; checked func F() { ch := make(chan int); keepIt(func(i int) { wait1(ch) }) }`, `possible deadlock: wait1, called here, waits for something f`},
		{`checked func F() { ch := make(chan int); f := func(i int) { ch <- i; close(ch) }; go func() { f(1) }() }`, `possible deadlock: this waits until somebody receives from c`},
		{`checked func F(f func(int)) requires calls(f) { var wg sync.WaitGroup; wg.Go(func() { f(1) }) }`, `the goroutine started on line 18 may still be running here.`},
		{`checked func F(f func(int)) { f(1) }`, `can't prove that this func isn't nil`},
		{`checked func F(f func(int)) { each(3, f) }`, `can't prove that this func isn't nil`},
		{`checked func F() { each(3, nil) }`, `can't prove that this func isn't nil`},
		{`checked func F() { var f func(int) int; f(1) }`, `can't prove that this func isn't nil`},
		{`pure type P struct { F func(int) int }; checked func F() { p := &P{}; p.F(1) }`, `can't prove that this func isn't nil`},
		{`pure type P struct { F func(int) int }; pure func ap(p P) int { return p.F(1) }; checked func F() { var p P; ap(p) }`, `this call does nothing, because a pure func only gives a res`},
		{`checked func F() { var a func(int) int; for i := 0; i < 3; i++ { a = adder() }; keepIt(func(i int) { fmt.Println(i) }); a(2) }`, `can't prove that this func isn't nil`},
		{`checked func F() { a := adder(); var b func(int) int; b = a; b(1) }`, `this func has variables of its own, so only one can have it.`},
		{`checked func F() { i := 0; each(3, func(k int) { i++ }); assert i == 0 }`, `can't prove this`},
		{`checked func F() { i := 0; f := func(i int) int { i++; return i }; j := f(5); assert i == 5 }`, `can't prove this`},
	} {
		err := goCheck(closuresGo + c[0])
		if err == nil || unused(err) {
			t.Errorf("accepted: %s", c[0])
		} else if !strings.Contains(err.Error(), c[1]) {
			t.Errorf("wrong error: %s\n%v", c[0], err)
		} else {
			t.Logf("refused: %s\n%v", c[0], err)
		}
	}
}
