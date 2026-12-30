package main

import (
	"go/ast"
	"go/importer"
	goparser "go/parser"
	"go/token"
	"go/types"
	"math/rand/v2"
	"os"
	"strings"
	"testing"
)

const bag = `data Bag { Empty(); Add(x int, rest Bag); Swap(x, y int, rest Bag) Path(Bag, Add(x, Add(y, rest)), Add(y, Add(x, rest))) }
data Nat { Zero(); Succ(n Nat) }
data Circle { Base(); Loop() Path(Circle, Base(), Base()) }
`

const prelude = `package p
pure func Identity[A any](x A) A { return x }
proof Stay[A any](x A) Path(A, x, x) { return func(i Interval) A { return x } }
`

func TestLessons(t *testing.T) {
	for _, name := range []string{"lesson1.cube", "lesson2.cube", "lesson3.cube", "lesson4.cube", "lesson5.cube", "lesson6.cube", "lesson9.cube", "lesson10.cube", "lesson11.cube", "lesson12.cube", "lesson15.cube", "lesson16.cube", "lesson17.cube", "lesson18.cube", "lesson19.cube", "lesson20.cube", "lesson21.cube", "lesson29.cube", "lesson29-hosts.cube", "lesson33.cube", "lesson34.cube"} {
		t.Run(name, func(t *testing.T) { testLesson(t, name) })
	}
}

func testLesson(t *testing.T, name string) {
	src, err := os.ReadFile("examples/" + name)
	if err != nil {
		t.Fatal(err)
	}
	_, out, err := process(name, src)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Count(strings.TrimSuffix(strings.TrimSuffix(string(out), onlyWide), buildFunc), "\n") != strings.Count(string(src), "\n") {
		t.Error("erasure moved lines")
	}
	fset := token.NewFileSet()
	f, err := goparser.ParseFile(fset, "out.go", out, 0)
	if err != nil {
		t.Fatal(err)
	}
	conf := types.Config{Importer: importer.ForCompiler(fset, "source", nil)}
	if _, err := conf.Check("p", fset, []*ast.File{f}, nil); err != nil {
		t.Error(err)
	}
}

func TestAccept(t *testing.T) {
	for name, src := range map[string]string{
		"endpoints of an unknown path compute":    `proof P[A any](x, y A, p Path(A, x, y)) Path(A, p(0), x) { return Stay[A](x) }`,
		"eta for paths":                           `proof P[A any](x, y A, p Path(A, x, y)) Path(Path(A, x, y), p, func(i Interval) A { return p(i) }) { return Stay[Path(A, x, y)](p) }`,
		"a square":                                `proof P[A any](x A) Path(Path(A, x, x), Stay[A](x), Stay[A](x)) { return func(i, j Interval) A { return x } }`,
		"dependent funext":                        `proof P[A any](B func(A) any, f, g func(x A) B(x), h func(x A) Path(B(x), f(x), g(x))) Path(func(x A) B(x), f, g) { return func(i Interval) func(x A) B(x) { return func(x A) B(x) { return h(x)(i) } } }`,
		"path between types":                      `proof P[A any](x A) Path(any, A, A) { return func(i Interval) any { return A } }`,
		"proof and pure stay ordinary names":      `func f() { proof := 1; pure := proof; _ = pure }`,
		"endpoints survive inside a type":         `proof P[A any](x, y A, p Path(A, x, y), q func(w A) Path(A, w, w)) Path(A, x, y) { return func(i Interval) A { return q(p(i))(0) } }`,
		"coe from i to i does nothing":            `proof P[A any](T func(i Interval) any, i Interval, a T(i)) Path(T(i), Transport(T, i, i, a), a) { return Stay[T(i)](a) }`,
		"coe of a function between unknown lines": `proof P[A any](S, T func(i Interval) any, f func(S(0)) T(0), x S(1)) Path(T(1), Transport(func(i Interval) any { return func(S(i)) T(i) }, 0, 1, f)(x), Transport(T, 0, 1, f(Transport(S, 1, 0, x)))) { return Stay[T(1)](Transport(T, 0, 1, f(Transport(S, 1, 0, x)))) }`,
		"coe of a dependent function":             `proof P[A any](S func(i Interval) any, T func(i Interval, x S(i)) any, f func(x S(0)) T(0, x), x S(1)) T(1, x) { return Transport(func(i Interval) any { return func(x S(i)) T(i, x) }, 0, 1, f)(x) }`,
		"round the circle twice": bag + `proof Twice() Path(Circle, Base(), Base()) { return func(i Interval) Circle { return CloseBox(Circle, 0, 1, Loop()(i), When(i == 0, func(j Interval) Circle { return Base() }), When(i == 1, func(j Interval) Circle { return Loop()(j) })) } }
proof Double(c Circle) Circle { switch c { case Base(): return Base(); case Loop()(i): return Twice()(i) } }
proof DoubleLoop() Path(Path(Circle, Base(), Base()), func(i Interval) Circle { return Double(Loop()(i)) }, Twice()) { return func(k Interval) Path(Circle, Base(), Base()) { return Twice() } }`,
		"zero isn't one": bag + `proof IsZero[A, B any](n Nat) any { switch n { case Zero(): return A; case Succ(m): return B } }
proof Q[A, B any](p Path(Nat, Zero(), Succ(Zero())), a A) B { return Transport(func(i Interval) any { return IsZero[A, B](p(i)) }, 0, 1, a) }`,
		"box at a function type": `proof P[A, B any](f, g, h func(A) B, p Path(func(A) B, f, g), q Path(func(A) B, g, h), x A) Path(B, f(x), h(x)) { return func(i Interval) B { return CloseBox(func(A) B, 0, 1, p(i), When(i == 0, func(j Interval) func(A) B { return f }), When(i == 1, func(j Interval) func(A) B { return q(j) }))(x) } }`,
		"transport moves the fields of data": `data Pair[A, B any] { Both(a A, b B) }
proof P[A, B any](p Path(any, A, B), a A, n int) Path(Pair[B, int], Transport(func(i Interval) any { return Pair[p(i), int] }, 0, 1, Both(a, n)), Both(Transport(func(i Interval) any { return p(i) }, 0, 1, a), n)) { return Stay[Pair[B, int]](Both(Transport(func(i Interval) any { return p(i) }, 0, 1, a), n)) }`,
		"arithmetic":        `proof P(x, y int) Path(int, 2*(x-y)+y, x-y+x) { return ByArithmetic(2*(x-y)+y, x-y+x) }`,
		"true is not false": `proof P[A, B any](p Path(bool, true, false), a A) B { return Transport(func(i Interval) any { if p(i) { return A }; return B }, 0, 1, a) }`,
		"ints compute":      `proof P(x int) Path(int, x+3-1, 1+x+1) { return Stay[int](x+2) }`,
		"short circuit":     `pure func F(xs []int, i int) bool { return 0 <= i && i < len(xs) && xs[i] == 7 || i > 3 }`,
		"or short circuit":  `pure func F(xs []int, i int) bool { return i < 0 || i >= len(xs) || xs[i] == 7 }`,
		"loose neighbours":  `pure func F(xs []int, i int) int requires 0 < i && i < len(xs) { return xs[i-1] }`,
		"guarded successor": `pure func F(xs []int, i int) int { if i < 0 || i >= len(xs)-1 { return 0 }; return xs[i+1] }`,
		"transitive":        `pure func F(xs []int, i, j int) int requires 0 <= i; requires i <= j; requires j < len(xs) { return xs[i] }`,
		"nested ifs":        `pure func F(xs []int, a, b int) int requires a < b && b < len(xs) { if a < 0 { if b < 0 { return 0 } else if b == 0 { return xs[b] } else { return xs[b-1] } }; return xs[a] + xs[b] }`,
		"contract on a generic call": `pure func F[A any](xs []A, i int) A requires 0 <= i && i < len(xs) { return xs[i] }
pure func G(xs []int, i int) int requires i == 0 && len(xs) > 2 { return F[int](xs, i+1) }`,
		"index in a contract":                `pure func F(xs []int) int requires len(xs) > 0 && xs[0] > 0 { return 10 / xs[0] }`,
		"divide":                             `pure func F(x, y int) int { if y != 0 { return x / y }; return x % 2 }`,
		"binary search shape with decreases": `pure func F(xs []int) int { n := len(xs); for n != 0 && n > 0 decreases n { n-- }; return n }`,
		"break keeps what is known":          `pure func F(xs []int) int ensures result <= len(xs) { i := 0; for i <= len(xs) invariant i <= len(xs) { if i >= len(xs) { break }; i++; if i == 0 { continue } }; return i }`,
		"loop in a func literal":             `pure func F(k int) func(int) int { return func(n int) int { t := 0; for i := range n { t += i + k }; return t } }`,
		"swap":                               `pure func F(a, b int) int requires a < b ensures result > 0 { a, b = b, a; if a > b { return 1 }; return 0 }`,
		"ensures speaks of the original parameter": `pure func F(n int) int requires n < 9 ensures result == n + 1 { n++; return n }`,
		"parameter shadows a builtin":              `pure func F(len int) int { return len }`,
	} {
		if _, _, err := process(name, []byte(prelude+src)); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestReject(t *testing.T) {
	for _, c := range []struct{ name, src, msg string }{
		{"all points equal", `proof P[A any](x, y A) Path(A, x, y) { return func(i Interval) A { return x } }`, "wrong place at i = 1"},
		{"self reference", `proof P[A any](x, y A) Path(A, x, y) { return P[A](x, y) }`, "can call itself only"},
		{"refl at different points", `proof P[A any](x, y A) Path(A, x, y) { return Stay[A](x) }`, "type mismatch"},
		{"type in type", `proof P[A any](x A) Path(any, any, any) { return func(i Interval) any { return any } }`, "type mismatch"},
		{"instantiate at any", `proof P[A any](x A) Path(any, A, A) { return Identity[any](A) }`, "type mismatch"},
		{"pure uses proof", `pure func P[A any](x A) A { return Stay[A](x)(0) }`, "proofs are erased"},
		{"any as interface in pure", `pure func P[A any](x any) any { return x }`, "only in a proof"},
		{"I returned", `proof P[A any](x A) func(i Interval) Interval { return func(i Interval) Interval { return i } }`, "only allowed as the type of a parameter"},
		{"point as dimension", `proof P[A any](x, y A, p Path(A, x, y)) A { return p(x) }`, "type mismatch"},
		{"wrong annotation", `proof P[A, B any](x A) func(B) A { return func(y A) A { return x } }`, "parameter type mismatch"},
		{"coe value at the wrong end", `proof P[A, B any](p Path(any, A, B), b B) B { return Transport(func(i Interval) any { return p(i) }, 0, 1, b) }`, "type mismatch"},
		{"coe is not the identity on an unknown type", `proof P[A any](a A) Path(A, Transport(func(i Interval) any { return A }, 0, 1, a), a) { return Stay[A](a) }`, "type mismatch"},
		{"two paths of types may transport differently", `proof P[A, B any](p, q Path(any, A, B), a A) Path(B, Transport(func(i Interval) any { return p(i) }, 0, 1, a), Transport(func(i Interval) any { return q(i) }, 0, 1, a)) { return Stay[B](Transport(func(i Interval) any { return p(i) }, 0, 1, a)) }`, "type mismatch"},
		{"coe in pure", `pure func P[A any](a A) A { return Transport(func(i Interval) any { return A }, 0, 1, a) }`, "A can be any type"},
		{"coe line must be types", `proof P[A any](a A) A { return Transport(func(i Interval) A { return a }, 0, 1, a) }`, "mismatch"},
		{"the loop isn't standing still", bag + `proof P() Path(Path(Circle, Base(), Base()), Loop(), Stay[Circle](Base())) { return func(k, i Interval) Circle { return Base() } }`, "wrong place"},
		{"swap ignored", bag + `pure func F(b Bag) int { switch b { case Empty(): return 0; case Add(x, r): return x; case Swap(x, y, r)(i): return y } }`, "doesn't respect Swap"},
		{"no case for the path", bag + `pure func F(b Bag) int { switch b { case Empty(): return 0; case Add(x, r): return x } }`, "no case for Swap"},
		{"path case in a proof", bag + `proof F(b Bag) Path(Bag, b, Empty()) { switch b { case Empty(): return Stay[Bag](Empty()); case Add(x, r): return F(r); case Swap(x, y, r)(i): return F(r) } }`, "mismatch"},
		{"a pure func can't use a path", bag + `pure func F(b Bag) Bag { return Swap(1, 2, b)(0) }`, "paths are erased"},
		{"negative type", `data Bad { Make(f func(Bad) bool) }`, "undefined: Bad"},
		{"type holding types", `data Big { Make(t any) }`, "any"},
		{"path constructor elsewhere", `data D { A(); B() Path(int, 0, 1) }`, "must be a Path in D"},
		{"recursion that doesn't shrink", bag + `pure func F(n Nat) int { switch n { case Zero(): return 0; case Succ(m): return F(n) } }`, "field taken out"},
		{"recursion on a rebuilt value", bag + `pure func F(n Nat) int { switch n { case Zero(): return 0; case Succ(m): return F(Succ(m)) } }`, "field taken out"},
		{"recursion outside a switch", bag + `proof F(n Nat) Path(Nat, n, Zero()) { return F(n) }`, "only inside a switch"},
		{"induction with a false base", bag + `proof F(n Nat) Path(Nat, n, Zero()) { switch n { case Zero(): return Stay[Nat](Zero()); case Succ(m): return F(m) } }`, "mismatch"},
		{"wall off the cap", `proof P[A any](x, y, z A, p Path(A, x, y), q Path(A, x, z)) Path(A, x, z) { return func(i Interval) A { return CloseBox(A, 0, 1, p(i), When(i == 0, func(j Interval) A { return x }), When(i == 1, func(j Interval) A { return q(j) })) } }`, "stand on the cap"},
		{"walls that disagree", `proof P[A any](x, y A, p, q Path(A, x, x)) Path(A, x, x) { return func(i Interval) A { return CloseBox(A, 0, 1, x, When(i == 0, func(j Interval) A { return p(j) }), When(i == 0, func(j Interval) A { return q(j) })) } }`, "doesn't meet"},
		{"no walls, wrong ends", `proof P[A any](x, y A) Path(A, x, y) { return func(i Interval) A { return CloseBox(A, 0, 1, x) } }`, "wrong place"},
		{"false arithmetic", `proof P(x, y int) Path(int, x+y, x) { return ByArithmetic(x+y, x) }`, "aren't equal by arithmetic"},
		{"no bounds", `pure func F(xs []int, i int) int { return xs[i] }`, "isn't negative"},
		{"no upper bound", `pure func F(xs []int, i int) int requires 0 <= i { return xs[i] }`, "below the length"},
		{"off by one", `pure func F(xs []int, i int) int requires 0 <= i && i <= len(xs) { return xs[i] }`, "below the length"},
		{"empty slice", `pure func F(xs []int) int { return xs[0] }`, "below the length"},
		{"wrong branch", `pure func F(xs []int, i int) int { if 0 <= i && i < len(xs) { return 0 }; return xs[i] }`, "isn't negative"},
		{"wrong order", `pure func F(xs []int, i int) bool requires 0 <= i { return xs[i] == 7 && i < len(xs) }`, "below the length"},
		{"successor may wrap", `pure func F(i int) int ensures i < result { return i + 1 }`, "what is ensured"},
		{"predecessor may wrap", `pure func F(i int) int requires i < 0 ensures result < 0 { return i - 1 }`, "what is ensured"},
		{"32-bit wrap", `pure func F(i int) int requires i < 3000000000 ensures i < result { return i + 1 }`, "what is ensured"},
		{"caller ignores the contract", `pure func F(xs []int, i int) int requires 0 <= i && i < len(xs) { return xs[i] }
pure func G(xs []int, i int) int { return F(xs, i) }`, "what F requires"},
		{"partial call", `pure func F(x, y int) int requires y != 0 { return x / y }
proof G(x int) func(int) int { return F(x) }`, "must be called directly"},
		{"contract smuggled as a value", `pure func F(x, y int) int requires y != 0 { return x / y }
proof G(x int) func(int, int) int { return F }`, "must be called directly"},
		{"divide by maybe zero", `pure func F(x, y int) int { return x / y }`, "divisor"},
		{"proof with requires", `proof F(x int) int requires x > 0 { return x }`, "belong on a pure func"},
		{"redefined builtin", `func len(xs []int) int { return 5 }`, "is redefined"},
		{"brace on its own line", "pure func F(x int) int\n{ return x }", "expected {"},
		{"call with square brackets missing", `pure func F(xs []int) int requires len(xs) > 0 { return xs(0) }`, "can't call"},
		{"i <= n may never end", `pure func F(n int) int { t := 0; for i := 0; i <= n; i++ { t++ }; return t }`, "that this loop ends"},
		{"forgot to move", `pure func F(n int) int { i := 0; t := 0; for i < n { t++ }; return t }`, "that this loop ends"},
		{"changes nothing", `pure func F(n int) int { for n > 0 { }; return n }`, "never end"},
		{"endless loop proves nothing", `pure func F[A any](n int) A { for { n++ } }`, "that this loop ends"},
		{"continue skips the step", `pure func F(n int) int { i := 0; for i < n { if i == 3 { continue }; i++ }; return i }`, "that this loop ends"},
		{"wrong decreases", `pure func F(n int) int { for n != 0 decreases n { n-- }; return n }`, "always decrease"},
		{"missing invariant", `pure func F(xs []int) int requires len(xs) > 0 { b := 0; for i := range xs { b = i }; return xs[b] }`, "index"},
		{"invariant false at the start", `pure func F(n int) int { t := 0; for i := range n invariant t > 0 { t += i }; return t }`, "when the loop starts"},
		{"invariant not kept", `pure func F(n int) int { t := 0; for i := range n invariant t < 5 { t = i }; return t }`, "keeps this invariant"},
		{"invariant not kept by continue", `pure func F(n int) int { t := 0; for i := range n invariant t < 5 { if i > 2 { t = 7; continue }; t = 1 }; return t }`, "keeps this invariant"},
		{"after a loop, old values are gone", `pure func F(n int) int ensures result == 0 { t := 0; for i := range n { t = i }; return t }`, "what is ensured"},
		{"after break, the condition is not known false", `pure func F(n int) int ensures result >= n { i := 0; for i < n { if i == 3 { break }; i++ }; return i }`, "what is ensured"},
		{"range counter changed", `pure func F(n int) int { for i := range n { i = 0 }; return n }`, "can't be changed"},
		{"captured variable", `pure func F(n int) func(int) int { t := 0; f := func(x int) int { return x + t }; t = 5; return f }`, "can't use it"},
		{"captured in a nested literal", `pure func F(n int) func(int) func(int) int { return func(y int) func(int) int { f := func(x int) int { return y }; y = 5; return f } }`, "can't use it"},
		{"assigned from a literal", `pure func F(n int) int { t := 0; f := func(x int) int { t = x; return x }; return f(3) + t }`, "can't"},
		{"inner variable is gone", `pure func F(n int) int { if n > 0 { t := 1; n = t }; return t }`, "undefined"},
		{"declared twice", `pure func F(n int) int { n := 1; return n }`, "already declared"},
		{"no return", `pure func F(n int) int { n++ }`, "without a return"},
		{"element assignment", `pure func F(xs []int) int requires len(xs) > 0 { xs[0] = 1; return 0 }`, "others may have it"},
		{"ensures after a caller broke requires", `pure func F(n int) int requires n > 0 ensures result > 0 { return n }
pure func G(n int) int ensures n > 0 { if n > 5 { return F(n) }; return n }`, "what is ensured"},
		{"blank is not a name", `pure func P[A any](_ A) A { return _ }`, "undefined"},
		{"duplicate", `pure func Identity[A any](x A) A { return x }`, "already declared"},
	} {
		_, _, err := process(c.name, []byte(prelude+c.src))
		if err == nil {
			t.Errorf("%s: accepted", c.name)
		} else if !strings.Contains(err.Error(), c.msg) {
			t.Errorf("%s: wrong error: %v", c.name, err)
		}
	}
}

// TestProverSound compares the prover with brute force. It uses 3-bit ints,
// from -4 to 3, so that every value and every overflow can be tried.
func TestProverSound(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	vars := []Value{VVar{0, "a"}, VVar{1, "b"}, VVar{2, "c"}}
	wrap := func(n int64) int64 { return (n+4)&7 - 4 }
	var num func(v Value, env []int64) int64
	num = func(v Value, env []int64) int64 {
		switch v := v.(type) {
		case VLit:
			return v.V.(int64)
		case VVar:
			return env[v.Level]
		case VPrim:
			return wrap(num(v.Args[0], env) + num(v.Args[1], env))
		}
		panic("num")
	}
	var truth func(v Value, env []int64) bool
	truth = func(v Value, env []int64) bool {
		switch v := v.(type) {
		case VLit:
			return v.V.(bool)
		case VIf:
			if truth(v.Cond, env) {
				return truth(v.Then, env)
			}
			return truth(v.Else, env)
		case VPrim:
			x, y := num(v.Args[0], env), num(v.Args[1], env)
			return v.Op == "<" && x < y || v.Op == "<=" && x <= y || v.Op == "==" && x == y
		}
		panic("truth")
	}
	term := func() Value {
		v := vars[r.IntN(3)]
		for r.IntN(3) == 0 {
			v = VPrim{Op: "+", Args: []Value{v, VLit{r.Int64N(8) - 4}}}
		}
		if r.IntN(5) == 0 {
			return VLit{r.Int64N(8) - 4}
		}
		return v
	}
	cond := func() Value {
		v := prim([]string{"<", "<=", "=="}[r.IntN(3)], term(), term())
		if r.IntN(3) == 0 {
			w := prim("<", term(), term())
			return choose(v, func() Value { return w }, func() Value { return VLit{r.IntN(2) == 0} })
		}
		return v
	}
	refuted, missed := 0, 0
	for range 3000 {
		var facts []Fact
		for range 2 + r.IntN(4) {
			facts = append(facts, Fact{cond(), r.IntN(2) == 0, 0})
		}
		possible, cases := false, 5000
		for n := range int64(512) {
			env := []int64{n&7 - 4, n>>3&7 - 4, n>>6&7 - 4}
			all := true
			for _, f := range facts {
				all = all && truth(f.V, env) == f.Is
			}
			possible = possible || all
		}
		switch got := refute(3, facts, nil, 3, &cases); {
		case got && possible:
			t.Fatalf("refuted facts that can all hold: %v", facts)
		case got:
			refuted++
		case !possible:
			if missed++; missed < 4 {
				t.Logf("missed %v", facts)
			}
		}
	}
	t.Logf("refuted %d, missed %d", refuted, missed)
	if refuted < 1000 || missed > 0 {
		t.Errorf("refuted %d, missed %d", refuted, missed)
	}
}

// Mix has everything at once. It is here twice: as Go, and as text for the
// checker, whose way of running loops must agree with Go's.
func Mix(a, b int) int {
	t := 1
	for i := range a {
		if i == 2 {
			continue
		}
		t, b := b, t+i
		if t := t - b; t > 3 {
			b = t
		} else if t == 0 {
			break
		}
		for j := 9; j > i; j -= 2 {
			b += j
			t = b - t
		}
		a = t - b
	}
	for k := a; k < b && t < 40; k++ {
		if k == 5 {
			return t - k
		}
		t += k - a
		a, t = t, a
	}
	return t + a - b
}

func TestLoopsMatchGo(t *testing.T) {
	src, err := os.ReadFile("gocube_test.go")
	if err != nil {
		t.Fatal(err)
	}
	_, text, _ := strings.Cut(string(src), "\nfunc Mix(")
	text, _, _ = strings.Cut(text, "\n}\n")
	src = []byte("package p\npure func Mix(" + text + "\n}\n")
	fset := token.NewFileSet()
	decls, _ := parseFile(fset.AddFile("mix", -1, len(src)), src, map[string]*Con{})
	ck := newChecker()
	defer func() {
		if e, ok := recover().(*Error); ok {
			t.Fatal(fset.Position(e.Pos), e.Msg)
		}
	}()
	ck.decl(decls[0])
	for a := range 14 {
		for b := -6; b < 14; b++ {
			fuel = 100000
			got := apply(apply(ck.Globals["Mix"].Val, VLit{int64(a)}), VLit{int64(b)})
			if want := (VLit{int64(Mix(a, b))}); got != Value(want) {
				t.Errorf("Mix(%d, %d) = %s, want %v", a, b, show(nil, got), want.V)
			}
		}
	}
}

func TestCounterUsedOnlyInInvariant(t *testing.T) {
	src := `package p
pure func F(xs []int) int
	ensures result <= len(xs)
{
	n := 0
	for i, x := range xs
		invariant n <= i
	{
		if x > 0 {
			n++
		}
	}
	return n
}
`
	_, out, err := process("f", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	f, err := goparser.ParseFile(fset, "f", out, 0)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := new(types.Config).Check("p", fset, []*ast.File{f}, nil); err != nil {
		t.Errorf("%v\n%s", err, out)
	}
}
