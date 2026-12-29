package main

import (
	"go/ast"
	"go/importer"
	goparser "go/parser"
	"go/token"
	"go/types"
	"strings"
	"testing"
)

const slot = prelude + `pure type Slot struct {
	Length, Index int
} requires 0 <= Index && Index < Length
pure type Point struct { X, Y int }
pure type Never struct { X int } requires false
pure type Named[A any] struct { Name A; Id int } requires Id > 0
pure type Room struct { Slot Slot; Items []int } requires Slot.Length == len(Items)
data Bag { Empty(); Add(x int, rest Bag); Swap(x, y int, rest Bag) Add(x, Add(y, rest)) == Add(y, Add(x, rest)) }
data Option[A any] { None(); Some(x A) }
pure func Add2(x, y int) int { return x + y }
`

func TestStructs(t *testing.T) {
	for name, src := range map[string]string{
		"make one":              `pure func F(n int) Slot { return Slot{Length: 3, Index: 1} }`,
		"in order":              `pure func F(n int) Slot { return Slot{3, 1} }`,
		"after a check":         `pure func F(n, i int) Slot { if 0 <= i && i < n { return Slot{Index: i, Length: n} }; return Slot{1, 0} }`,
		"use what it requires":  `pure func F(xs []int, s Slot) int requires len(xs) == s.Length { return xs[s.Index] }`,
		"without a requires":    `pure func F(p Point) Point { return Point{p.Y, p.X} }`,
		"nested":                `pure func F(r Room) int { return r.Items[r.Slot.Index] }`,
		"in a slice":            `pure func F(xs []int, ss []Slot, i int) int requires 0 <= i && i < len(ss) { s := ss[i]; if s.Length <= len(xs) { return xs[s.Index] }; return 0 }`,
		"generic":               `pure func F[A any](x Named[A]) Named[int] { return Named[int]{Name: 100 / x.Id, Id: x.Id} }`,
		"infer inside":          `pure func F(n int) Named[Option[int]] { return Named[Option[int]]{Name: None(), Id: 1} }`,
		"returned by a func":    `pure func G(n int) Slot requires n > 0 { return Slot{n, 0} }; pure func F(n int) int { return G(4).Index }`,
		"literal in an if":      `pure func F(n int) int { if (Slot{3, 1}).Index == 1 { return 1 }; return 0 }`,
		"literal in brackets":   `pure func G(s Slot) bool { return true }; pure func F(n int) int { if G(Slot{3, 1}) { return 1 }; return 0 }`,
		"fields compute":        `proof P(n int) Slot{3, 1}.Index == 1 { return Stay(1) }`,
		"eta":                   `proof P(p Point) Point{p.X, p.Y} == p { return Stay(p) }`,
		"eta with a requires":   `proof P(s Slot) Slot{s.Length, s.Index} == s { return Stay(s) }`,
		"generic eta":           `proof P[A any](s Named[A]) Named[A]{s.Name, s.Id} == s { return Stay(s) }`,
		"equal fields":          `proof P(s, t Slot, ls s.Length == t.Length, is s.Index == t.Index) s == t { return func(along Interval) Slot { return Slot{ls(along), is(along)} } }`,
		"fields of a path":      `proof P(s, t Slot, st s == t) s.Index == t.Index { return func(along Interval) int { return st(along).Index } }`,
		"transport a struct":    `proof P[A, B any](ab A == B, a A) Named[B] { return Transport(func(along Interval) any { return Named[ab(along)] }, 0, 1, Named[A]{a, 3}) }`,
		"never":                 `pure func F(xs []int, n Never) int { return xs[n.X] }`,
		"equation of functions": `proof P[A, B any](f, g func(A) B, h func(x A) f(x) == g(x)) f == g { return func(along Interval) func(x A) B { return func(x A) B { return h(x)(along) } } }`,
		"equation of types":     `proof P[A, B any](ab A == B) []A == []B { return func(along Interval) any { return []ab(along) } }`,
		"equation of kinds":     `proof P[F[_] any, G[_] any, A any](fg F == G) F[A] == G[A] { return func(along Interval) any { return fg(along)(A) } }`,
		"equation of equations": `proof P[A any](x, y A, p, q x == y, pq p == q) p == q { return pq }`,
		"the right side knows":  `proof P(b Option[int], h None() == b) None() == b { return h }`,
		"short Path":            `proof P[A any](x A) Path(x, x) { return Stay(x) }`,
		"a path literal first":  `proof P[A any](x, y A, p x == y) (func(i Interval) A { return p(i) }) == p { return Stay(p) }`,
		"with arithmetic":       `proof P(x int) x + 1 - 1 == x { return Stay(x) }`,
		"bool stays bool":       `pure func F(x int, b bool) bool { return (x == 3) == b != true }`,
		"bools known":           `pure func F(z int, a, b bool) int requires a == b && a { if b { return 1 }; return 1 / z }`,
		"a law": `pure type Monoid[A any] struct { Zero A; Add func(x, y A) A; Left proof(x A) Add(Zero, x) == x }
proof L(x int) Add2(0, x) == x { return Stay(x) }
pure var M = Monoid[int]{Zero: 0, Add: Add2, Left: L}`,
		"a bare law": `pure type Two struct { X int; Law X == 2 }
pure var T = Two{X: 2, Law: Stay(2)}`,
	} {
		if err := goCheck(slot + src); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestStructsReject(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		"doesn't fit":               {`pure func F(n int) Slot { return Slot{Length: 3, Index: 7} }`, "what Slot requires"},
		"not known to fit":          {`pure func F(n, i int) Slot { return Slot{n, i} }`, "what Slot requires"},
		"missing field":             {`pure func F(n int) Slot { return Slot{Index: 3} }`, "what Slot requires"},
		"zero value":                {`pure func F(n int) Slot { return Slot{} }`, "what Slot requires"},
		"unknown field":             {`pure func F(n int) Slot { return Slot{Length: 3, Idx: 1} }`, "no field Idx"},
		"wrong type":                {`pure func F(n int) Point { return Point{true, 1} }`, "type mismatch"},
		"index another slice":       {`pure func F(xs []int, s Slot) int { return xs[s.Index] }`, "below the length"},
		"different structs":         {`proof P(p Point) Point{p.Y, p.X} == p { return Stay(p) }`, "type mismatch"},
		"path that leaves":          {`proof P(s, t Slot, is s.Index == t.Index) s == t { return func(along Interval) Slot { return Slot{s.Length, is(along)} } }`, "wrong place"},
		"path to nowhere":           {`proof P(n, i int, p i == 9, h Slot) Slot { return Slot{h.Length, p(1)} }`, "what Slot requires"},
		"nothing from nothing":      {`pure func F(xs []Never, i int) int { if 0 <= i && i < len(xs) && xs[i].X == 0 { return 1 }; return 1 / 0 }`, "divisor"},
		"nothing from nothing 2":    {`pure func G(xs []Never, i int) int { if 0 <= i && i < len(xs) { return xs[i].X }; return 0 }; pure func F(xs []Never, i int) int { if G(xs, i) == 3 || i == 4 { return 1 / 0 }; return 1 }`, "divisor"},
		"itself":                    {`pure type Loop struct { X Loop } requires true`, "can't be part of another one"},
		"proof field":               {`pure type T struct { X int; P proof(x int) x == x } requires true`, "put the condition in the requires"},
		"requires a bag":            {`pure func F(a, b Bag) bool { return a == b }`, "or pointers, but this"},
		"requires that crashes":     {`pure type T struct { X int } requires 1 / X == 1`, "divisor"},
		"equation in code":          {`pure func F(x int) x == x { return x }`, "only in a proof"},
		"different types":           {`proof P(x int, b bool) x == b { return Stay(x) }`, "type mismatch"},
		"points of the interval":    {`proof P(i Interval) i == i { return Stay(1) }`, "interval"},
		"too large for any":         {`proof P[A any](x A) A { return x }; proof Q(x int) int { return P[any == any](Stay(any)) }`, ""},
		"bundles aren't small":      {`pure type M struct { X int; F func(int) int }; proof P[A any](x int) int { return x }; proof Q[N M](x int) int { return P[N == N](x) }`, ""},
		"true isn't false":          {`proof P(x int) true == false { return Stay(true) }`, "type mismatch"},
		"switch on a struct":        {`pure func F(s Slot) int { switch s { case Empty(): return 1 } }`, "use its fields"},
		"a var for a plain struct":  {`pure var P = Point{X: 1, Y: 2}; func f() { P.X = 3 }`, "nothing may change it"},
		"same field twice":          {`pure func F(n int) Point { return Point{X: 1, X: 2} }`, "twice"},
		"path in a kept struct":     {`pure type T struct { X int; P X == 2 } requires true`, ""},
		"constant along isn't free": {`proof P(b, c Bag, bc b == c, s Slot) Slot { return Slot{s.Length, s.Index + 1} }`, "what Slot requires"},
	} {
		err := goCheck(slot + c.src)
		if err == nil {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		} else {
			t.Logf("%s: %v", name, err)
		}
	}
}

func TestStructGo(t *testing.T) {
	_, out, err := process("t.cube", []byte("package p\n\npure type Slot struct {\n\tLength int\n\tIndex  int\n} requires 0 <= Index &&\n\tIndex < Length\n\n// Next\nfunc G() {}\n"))
	if err != nil {
		t.Fatal(err)
	}
	var lines []string
	for l := range strings.Lines(string(out)) {
		lines = append(lines, strings.TrimSpace(l))
	}
	if got := strings.Join(lines, "\n"); got != "package p\n\ntype Slot struct {\nLength int\nIndex  int\n}\n\n\n// Next\nfunc G() {}" {
		t.Errorf("%q", got)
	}
}

// goLibrary finds what the tests import, such as sync.
var goLibrary = importer.ForCompiler(token.NewFileSet(), "source", nil)

// goCheck checks src, and then the Go that comes out.
func goCheck(src string) error {
	_, out, err := process("t.cube", []byte(src))
	if err != nil {
		return err
	}
	return typeCheck(out)
}

func typeCheck(out []byte) error {
	fset := token.NewFileSet()
	f, err := goparser.ParseFile(fset, "out.go", out, 0)
	if err != nil {
		return err
	}
	_, err = (&types.Config{Importer: goLibrary}).Check("p", fset, []*ast.File{f}, nil)
	return err
}
