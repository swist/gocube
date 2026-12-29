package main

import (
	"math/rand/v2"
	"strings"
	"testing"
)

const viewsGo = `package main

import "fmt"

pure type Point struct { X, Y int }
pure type Bag struct { Items []int; P Point; A [2]int }

checked func (p *Point) Move(k int) preserves owns(p) ensures p.X == old(p.X) + k && p.Y == old(p.Y) { p.X += k }
checked func Set(xs []int, k int) requires owns(xs) ensures len(xs) == 0 || xs[0] == k { if len(xs) > 0 { xs[0] = k } }
checked func Put(p *int, k int) preserves owns(p) ensures *p == k { *p = k }
checked func Each(n int, f func(int)) requires calls(f) { for i := 0; i < n; i++ { f(i) } }
checked func Counter(k int) func(int) int ensures owns(result) { return func(x int) int { k += x; return k } }
checked func Total(xs []int) (n int) { for _, x := range xs { n += x }; return n }
checked var hits int
checked var log []int

`

// TestViewsRandom has several names for the same memory: parts of slices, rows of a grid,
// pointers to variables, fields and elements, and funcs that change what is around them.
func TestViewsRandom(t *testing.T) {
	mayHang(t)
	const start = "a := 1; b := 2; xs := []int{1, 2, 3}; ys := make([]int, 2); g := [][]int{{4, 5}, {6}, nil}; v := Point{1, 2}; bag := &Bag{Items: []int{7, 8}}; arr := [3]int{1, 2, 3}; "
	look := []string{"a", "b", "len(xs)", "len(ys)", "xs[0]", "xs[1]", "xs[2]", "ys[0]", "len(g[0])", "g[0][0]", "g[0][1]", "g[1][0]", "v.X", "v.Y", "len(bag.Items)", "bag.Items[0]", "bag.P.X", "bag.A[1]", "arr[0]", "arr[1]", "len(g[2])"}
	names := []string{"s", "u", "w"}
	randomPrograms{header: viewsGo, start: start, used: "a, b, xs, ys, g, v, bag, arr", look: look, steps: 22, least: 0.3, stmt: func(r *rand.Rand, none string) string {
		pick := func(list ...string) string { return list[r.IntN(len(list))] }
		num := func() string { return pick("0", "1", "2", "a", "b") }
		slice := func() string {
			s := pick("xs", "ys", "xs", "g[0]", "g[1]", "g["+num()+"]", "bag.Items", pick(names...), pick(names...))
			if r.IntN(4) == 0 {
				return s + pick("[1:]", "[:1]", "[0:2]", "[1:2]", "[:]", "["+num()+":]")
			}
			return s
		}
		place := func() string {
			return pick("a", "b", "v.X", "v.Y", "bag.P.X", "bag.P.Y", "arr["+num()+"]", "bag.A["+num()+"]", "*p", "*q", "xs["+num()+"]", slice()+"["+num()+"]", slice()+"["+num()+"]", "pt.X", "g["+num()+"]["+num()+"]")
		}
		expr := func() string {
			e := pick("3", "7", place(), place(), "len("+slice()+")", "Total("+slice()+")")
			if r.IntN(3) == 0 {
				e += pick(" + ", " - ") + pick("1", "2", place())
			}
			return e
		}
		var stmt func(depth int) string
		stmt = func(depth int) string {
			switch r.IntN(24) {
			case 0, 1, 2, 3:
				return place() + " = " + expr()
			case 4, 5, 6:
				return pick(names...) + pick(" := ", " := ", " = ") + slice()
			case 7, 8:
				return pick("p", "q") + pick(" := ", " := ", " = ") + "&" + place()
			case 9:
				return "pt := &" + pick("v", "bag.P")
			case 10:
				return pick("pt", "v", "bag.P") + ".Move(" + expr() + ")"
			case 11:
				return "Set(" + slice() + ", " + expr() + ")"
			case 12:
				return "Put(&" + place() + ", " + expr() + ")"
			case 13, 14:
				s := slice()
				return s + " = append(" + s + ", " + expr() + ")"
			case 15:
				return pick("g[0]", "g["+num()+"]", "bag.Items", "xs", "ys") + " = " + pick("[]int{a, 9}", "make([]int, 2)", slice(), "nil")
			case 16:
				return "copy(" + slice() + ", " + slice() + ")"
			case 17:
				return "arr2 := arr; arr2[0] = " + expr() + "; a = arr2[0] + arr[0]"
			case 18:
				return "v2 := v; v2.X = " + expr() + "; b = v2.X + v.X"
			}
			if depth == 0 {
				return pick("a++", "b--")
			}
			in := func() string { return stmt(depth-1) + "; " + stmt(depth-1) }
			switch r.IntN(8) {
			case 0:
				return "for i := 0; i < 2; i++ { " + in() + " }"
			case 1:
				return "for i, row := range g { if len(row) > " + pick("0", "1") + " { row[0] = " + pick("i", expr()) + " }; _ = i; " + stmt(depth-1) + " }"
			case 2:
				return "for i := range " + slice() + " { _ = i; " + slice() + "[i] = " + expr() + "; " + stmt(depth-1) + " }"
			case 3:
				return "f := func(k int) { " + in() + " }; f(" + expr() + "); " + stmt(0) + "; f(1)"
			case 4:
				return "Each(2, func(i int) { " + in() + " })"
			case 5:
				return "c := Counter(" + expr() + "); a = c(" + expr() + "); b = c(1)"
			}
			return "if " + expr() + " < " + expr() + " { " + in() + " } else { " + stmt(depth-1) + " }"
		}
		return stmt(2)
	}}.run(t, 24)
}

const sharedGo = `package p
pure type L struct { Xs []int; N int }
checked func Two(xs, ys []int) preserves owns(xs) && owns(ys) { }
checked func Zero(xs []int) preserves owns(xs) { }
checked func One(l *L, p *int) preserves owns(l) && owns(p) { }
checked func Reset2(l *L, p *int) requires owns(l) && owns(p) { }
checked func Reset(l *L) preserves owns(l) ensures len(l.Xs) == 1 && l.Xs[0] == 0 { l.Xs = []int{0}; l.N = 8 }
checked func W(p, q *int) preserves owns(p) && owns(q) ensures *p == 1 && *q == 2 { *p = 1; *q = 2 }
`

// TestViews has two variables with some of the same memory.
func TestViews(t *testing.T) {
	for _, src := range []string{
		`checked func G() { p := [][]int{{2}, {3}}; q := p[0]; p[0] = []int{1}; assert q[0] == 2 }`,
		`checked func G() { p := [][]int{{2}, {3}}; q := p[0]; q[0] = 7; p[0] = []int{1}; assert q[0] == 7 && p[0][0] == 1 }`,
		`checked func G() { p := [][]int{{2}, {3}}; q := p[0]; q[0] = 7; assert p[0][0] == 7 }`,
		`checked func G() { p := [][]int{{2}, {3}}; q := p[0]; p[1] = nil; q[0] = 7; assert p[0][0] == 7 }`,
		`checked func G() { p := []int{1}; q := p; p = []int{2}; q[0] = 3; assert p[0] == 2 && q[0] == 3 }`,
		`checked func G() { p := []int{1}; q := p; q[0] = 3; assert p[0] == 3 }`,
		`checked func G() { p := [][]int{{1}, {2}}; for y, row := range p { for x := range row { row[x] = y } } }`,
	} {
		if err := goCheck(sharedGo + src); err != nil && !unused(err) {
			t.Errorf("%s\n%v", src, err)
		}
	}
}

func TestViewsReject(t *testing.T) {
	for _, c := range [][2]string{
		{`checked func F() { var a [2]int; xs := a[:]; a[0] = 1; assert xs[0] == 0 }`, `can't prove this`},
		{`checked func F() { xs := []int{1,2,3}; ys := xs[1:]; ys[0] = 5; assert xs[1] == 2 }`, `can't prove this`},
		{`checked func F() { xs := []int{1,2,3}; ys := xs[1:]; xs[1] = 5; assert ys[0] == 2 }`, `can't prove this`},
		{`checked func F() { xs := []int{1,2,3}; ys := xs; ys[0] = 5; assert xs[0] == 1 }`, `can't prove this`},
		{`checked func F() { xs := []int{1,2,3}; p := &xs[0]; xs[0] = 5; assert *p == 1 }`, `can't prove this`},
		{`checked func F() { xs := []int{1,2,3}; p := &xs[0]; *p = 5; assert xs[0] == 1 }`, `can't prove this`},
		{`checked func F() { xs := []int{1,2,3}; p := &xs[0]; xs = append(xs, 4); *p = 5; assert xs[0] == 1 }`, `this can't be used any more, because append on line 9 may ha`},
		{`checked func F() { xs := []int{1,2,3}; p := &xs[0]; xs = append(xs, 4); *p = 5; assert xs[0] == 5 }`, `this can't be used any more, because append on line 9 may ha`},
		{`checked func F() { xs := []int{1,2,3}; ys := xs[:1]; ys = append(ys, 9); assert xs[1] == 2 }`, `can't prove this`},
		{`checked func F() { xs := []int{1,2,3}; ys := xs[:2]; Two(xs, ys) }`, `and this may have some of the same memory`},
		{`checked func F() { xs := []int{1,2,3}; ys := xs[:2]; Two(ys, xs[1:]) }`, `and this may have some of the same memory`},
		{`checked func F() { xs := []int{1,2,3}; W(&xs[0], &xs[0]) }`, `one pointer and one pointer may be the same memory, or have`},
		{`checked func F(i, j int) requires 0 <= i && i < 3 && 0 <= j && j < 3 { xs := []int{1,2,3}; W(&xs[i], &xs[j]) }`, `one pointer and one pointer may be the same memory, or have`},
		{`checked func F(l *L) preserves owns(l) requires len(l.Xs) > 0 { p := &l.Xs[0]; Reset(l); *p = 5; assert l.Xs[0] == 5 }`, `this is a part of l, and somebody else had that since. It ma`},
		{`checked func F(l *L) preserves owns(l) requires len(l.Xs) > 0 { p := &l.Xs[0]; l.Xs = nil; *p = 5; assert len(l.Xs) > 0 }`, `can't prove this`},
		{`checked func F(l *L) preserves owns(l) requires len(l.Xs) > 0 { p := &l.Xs[0]; One(l, p) }`, `can't prove what One requires: owns(l)`},
		{`checked func F(l *L) preserves reads(l) requires len(l.Xs) > 0 { p := &l.Xs[0]; *p = 3 }`, `write requires reads(...) and leave it out of ensures: what`},
		{`checked func F(l *L) requires owns(l) && len(l.Xs) > 0 ensures owns(l) { p := &l.Xs[0]; go Reset2(l, p) }`, `can't prove what Reset2 requires: owns(l)`},
		{`checked func F() *int ensures owns(result) { xs := []int{1,2,3}; p := &xs[0]; return p }`, `can't prove what is ensured here: owns(p)`},
		{`checked func F() { xs := []int{1,2,3}; p := &xs[0]; for i := 0; i < 3; i++ { xs = []int{i}; assert *p == 1 }; *p = 4; assert xs[0] == 4 }`, `can't prove this`},
		{`checked func F() { xs := []int{1,2,3}; p := &xs[0]; for i := 0; i < 3; i++ { *p = i }; assert xs[0] == 1 }`, `can't prove this`},
		{`checked func F() { xs := []int{1,2,3}; for i := 0; i < 3; i++ { p := &xs[i]; *p = i }; assert xs[0] == 1 }`, `can't prove this`},
		{`checked func F() { xs := []int{1,2,3}; for i := range xs { p := &xs[i]; *p = i }; assert xs[1] == 2 }`, `can't prove this`},
		{`checked func F(l *L) preserves owns(l) requires len(l.Xs) > 0 && l.Xs[0] == 1 { for i := range l.Xs { p := &l.Xs[i]; *p = 2 }; assert l.Xs[0] == 1 }`, `can't prove this`},
		{`checked func F(l *L) preserves owns(l) requires l.N == 1 { for i := range l.Xs { l.N = i }; assert l.N == 1 }`, `can't prove this`},
		{`checked func F(l *L) preserves owns(l) requires l.N == 1 { for i := range l.Xs { Reset(l) }; assert l.N == 1 }`, `can't prove this`},
		{`checked func F(l *L) preserves owns(l) requires len(l.Xs) == 1 { for i := 0; i < 2; i++ { l.Xs = append(l.Xs, i) }; assert len(l.Xs) == 1 }`, `can't prove this`},
		{`checked func F(l *L) preserves owns(l) requires len(l.Xs) == 1 { ys := l.Xs; ys[0] = 5; assert l.Xs[0] == old(l.Xs[0]) }`, `can't prove this`},
		{`checked func F(l *L) preserves owns(l) requires len(l.Xs) == 1 { ys := l.Xs; l.Xs[0] = 5; assert ys[0] == old(l.Xs[0]) }`, `can't prove this`},
		{`checked func F() { s := []int{1,2,3}; t := s; s = s[1:]; s[0] = 9; assert t[1] == 2 }`, `can't prove this`},
		{`checked func F() { s := []int{1,2,3}; s = s[:0]; s = append(s, 7); s = s[:3]; assert s[0] == 1 }`, `can't prove this`},
		{`checked func F() { s := []int{1,2,3}; f := func(x int) int { s[0] = 3; return x }; assert f(1) == 1 }`, `can't prove that this index is below the length`},
		{`checked func F() { a := [3]int{1,2,3}; b := a; b[0] = 3; assert a[0] == 3 }`, `can't prove this`},
		{`checked func F() { a := [3]int{1,2,3}; p := &a[0]; b := a; *p = 3; assert a[0] == 1 }`, `can't prove this`},
		{`checked func F() { a := [3]int{1,2,3}; p := &a; b := p[:]; b[0] = 9; assert a[0] == 1 }`, `[i:j] needs a slice or a string, but this has type *[3]int`},
		{`checked func F() { a := [3]int{1,2,3}; p := &a; p[0] = 9; assert a[0] == 1 }`, `can't write to this, because it has type *[3]int`},
		{`checked func F() { x := 1; p := &x; for i := 0; i < 3; i++ { x = i }; assert *p == 1 }`, `can't prove this`},
		{`checked func F() { s := []int{1,2,3}; t := s[:2]; u := t[:1]; u[0] = 4; assert s[0] == 1 }`, `can't prove this`},
		{`checked func F() { s := make([]int, 1, 3); t := append(s, 1); u := append(s, 2); assert t[1] == 1 }`, `append only works as x = append(x, ...), on a line of its ow`},
		{`checked func F() { s := []int{1,2,3}; t := append(s[:1], 5); assert s[1] == 2 }`, `append only works as x = append(x, ...), on a line of its ow`},
		{`checked func F(xs []int) requires len(xs) > 1 { p := &xs[0]; *p = 3 }`, `can't write to xs, because others may have it. Use a slice m`},
		{`checked func F(xs []int) requires len(xs) > 1 { ys := xs[1:]; ys[0] = 3 }`, `can't write to ys, because others may have it. Use a slice m`},
		{`checked func F(xs []int) requires len(xs) > 1 { Zero(xs[1:]) }`, `can't write to xs, because others may have it. Use a slice m`},
		{`checked func F() { l := L{Xs: []int{1}}; m := l; m.Xs[0] = 3; assert l.Xs[0] == 1 }`, `this would copy a L, which has a slice that grows with appen`},
		{`checked func F(l *L) preserves owns(l) requires len(l.Xs) > 0 { m := *l; m.Xs[0] = 3; assert l.Xs[0] == old(l.Xs[0]) }`, `this would copy a L, which has a slice that grows with appen`},
		{`checked func F() { g := [][]int{{1},{2}}; r := g[0]; r[0] = 7; assert g[0][0] == 1 }`, `can't prove this`},
		{`checked func F() { r := []int{1}; g := [][]int{r, r}; g[0][0] = 7; assert g[1][0] == 1 }`, `something writes to this inner slice, so it has to be new: m`},
		{`checked func G() (a, b []int) ensures len(a) == 2 && len(b) == 2 { a = make([]int, 2); b = a[:]; return a, b }; checked func F() { x, y := G(); x[0] = 5; assert y[0] == 5 }`, `can't write to x, because others may have it. Use a slice ma`},
		{`checked func G() (a, b []int) ensures len(a) == 2 && len(b) == 2 && a[0] == b[0] { a = make([]int, 2); b = a; return a, b }; checked func F() { x, y := G(); x[0] = 5; y[0] = 6; assert x[0] == 5 }`, `can't write to x, because others may have it. Use a slice ma`},
		{`checked func F() []int { xs := make([]int, 2); ys := xs[:]; ys[0] = 2; l := L{Xs: ys}; l.Xs[0] = 1; assert xs[0] == 2; return ys }`, `Xs grows with append, so it needs a slice of its own: make(.`},
		{`checked func F() { xs := make([]int, 2); l := &L{Xs: xs}; l.Xs[0] = 1; assert xs[0] == 0 }`, `Xs grows with append, so it needs a slice of its own: make(.`},
		{`checked func F() { xs := make([]int, 2); ys := xs[:]; ys[0] = 0; l := &L{Xs: ys}; l.Xs[0] = 1; assert xs[0] == 0 }`, `Xs grows with append, so it needs a slice of its own: make(.`},
		{`checked func F() { xs := make([]int, 2); p := &xs[0]; l := &L{Xs: xs}; l.Xs[0] = 1; assert *p == 0 }`, `a struct has this slice on line 9, so get to it from there`},
		{`checked func F() { xs := make([]int, 2); p := &xs[0]; l := &L{Xs: xs}; *p = 1; assert l.Xs[0] == 0 }`, `can't write to this any more, because xs is used as a value`},
		{`checked func F(l *L) preserves owns(l) { m := *l; assert m.N == l.N; p := &l.N; *p = 5; assert l.N == m.N }`, `can't prove this`},
		{`checked func F(l *L) preserves owns(l) { p := &l.N; q := &l.N; *p = 5; *q = 6; assert *p == 5 }`, `can't prove this`},
		{`checked func F(l *L) preserves owns(l) requires len(l.Xs) > 0 { ys := l.Xs; ys[0] = 1; m := &L{Xs: ys}; m.Xs[0] = 2; assert l.Xs[0] == 1 }`, `Xs grows with append, so it needs a slice of its own: make(.`},
		{`checked func F() { xs := make([]int, 2); p := &xs[0]; q := &p; l := &L{Xs: xs}; l.Xs[0] = 1; assert **q == 0 }`, `& doesn't work on this here. Copy it to a variable first`},
		{`checked func F() { xs := make([]int, 2); for i := 0; i < 3; i++ { p := &xs[0]; *p = 3; l := &L{Xs: xs}; l.Xs[0] = 1 } }`, `can't write to this any more, because xs is used as a value`},
		{`checked func F(p [][]int) { }; checked func G() { p := make([][]int, 2); p[0] = make([]int, 1); for y := range p { row := p[y]; for x := range row { row[x] = 2 } }; assert p[0][0] == 0 }`, `can't prove this`},
		{`checked func G() { p := make([][]int, 2); p[0] = make([]int, 1); row := p[0]; for x := range row { row[x] = 2 }; assert p[0][0] == 0 }`, `can't prove this`},
		{`checked func G() { p := make([][]int, 2); p[0] = make([]int, 1); for _, row := range p { for x := range row { row[x] = 2 } }; assert p[0][0] == 0 }`, `can't prove this`},
		{`checked func G() { p := make([][]int, 2); p[0] = make([]int, 1); for _, row := range p { if len(row) > 0 { row[0] = 2 } }; assert p[0][0] == 0 }`, `can't prove this`},
		{`checked func G() { xs := []int{1, 2, 3}; ys := xs[1:]; for i := range ys { ys[i] = 0 }; assert xs[1] == 2 }`, `can't prove this`},
		{`checked func G() { xs := []int{1, 2, 3}; ys := xs[:]; for len(ys) > 1 { ys[0] = 5; ys = ys[1:] }; assert xs[0] == 1 }`, `can't write to ys, because others may have it. Use a slice m`},
		{`checked func G() { xs := []int{1, 2, 3}; ys := xs[:]; for i := 0; i < 2; i++ { ys[0] = 5; ys = []int{1} }; assert xs[0] == 1 }`, `can't write to ys, because others may have it. Use a slice m`},
		{`checked func G() { xs := []int{1, 2, 3}; ys := xs[1:]; zs := ys[1:]; for i := range zs { zs[i] = 0 }; assert xs[2] == 3 }`, `can't prove this`},
		{`checked func G() { xs := []int{1, 2, 3}; ys := xs[1:]; zs := ys[1:]; for i := range zs { zs[i] = 0 }; assert ys[1] == 3 }`, `can't prove this`},
		{`checked func G() { xs := []int{1, 2, 3}; for i := 0; i < 1; i++ { ys := xs[1:]; for i := range ys { ys[i] = 0 } }; assert xs[2] == 3 }`, `can't prove this`},
		{`checked func G() { xs := []int{1, 2, 3}; ys := xs[1:]; for i := range xs { xs[i] = 0 }; assert ys[1] == 3 }`, `can't prove this`},
		{`checked func G() { p := make([][]int, 2); q := p[0]; for _, row := range p { if len(row) > 0 { row[0] = 2 } }; p[0] = []int{1}; assert len(q) == 1 }`, `can't prove this`},
		{`checked func G() { p := [][]int{{1}, {2}}; q := p[1]; for _, row := range p { row = append(row, 3); row[0] = 7 }; assert q[0] == 2 }`, `this can't be used any more, because a round of this loop ma`},
		{`checked func G() { p := [][]int{{1}, {2}}; q := p[1]; for _, row := range p { if len(row) > 0 { row[0] = 7 } }; assert q[0] == 2 }`, `can't prove this`},
		{`checked func G() { b := &LL{X: []int{1, 2}}; ys := b.X; for i := range ys { ys[i] = 3 }; assert b.X[0] == 1 }; pure type LL struct { X []int }`, `can't prove this`},
		{`checked func G() { b := &LL{X: []int{1, 2}}; ys := b.X; for i := range ys { b.X[i] = 3 }; assert ys[0] == 1 }; pure type LL struct { X []int }`, `can't prove this`},
		{`checked func G() { bs := []LL{{X: []int{1, 2}}}; for _, b := range bs { for i := range b.X { b.X[i] = 3 } }; k := bs[0].X; assert len(k) > 0 && k[0] == 1 }; pure type LL struct { X []int }`, `this would copy a LL, which has a slice that grows with appe`},
		{`checked func G() { p := make([][]int, 2); q := p[0]; p[0] = []int{1}; assert len(q) == 1 }`, `can't prove this`},
		{`checked func G() { p := [][]int{{2}, {3}}; q := p[0]; q[0] = 7; p[0] = []int{1}; assert q[0] == 1 }`, `can't prove this`},
		{`checked func G(i int) requires 0 <= i && i < 2 { p := [][]int{{2}, {3}}; q := p[0]; p[i] = []int{1}; assert q[0] == 2 }`, `this can't be used any more, because another slice may be th`},
		{`checked func G() { p := [][]int{{2}, {3}}; q := p[0]; for i := range p { p[i] = []int{1} }; assert q[0] == 1 }`, `this can't be used any more, because a round of this loop ma`},
		{`checked func G() { p := []int{1}; q := p; p = []int{2}; q[0] = 3; assert p[0] == 3 }`, `can't prove this`},
		{`checked func G() { p := []int{1}; q := p; q[0] = 3; p = []int{2}; assert q[0] == 2 }`, `can't prove this`},
		{`checked func G() { p := [][]int{{2}, {3}}; q := p[0]; q = append(q, 1); q[0] = 5; assert p[0][0] == 5 }`, `can't prove this`},
	} {
		err := goCheck(sharedGo + c[0])
		if err == nil || unused(err) {
			t.Errorf("accepted: %s", c[0])
		} else if !strings.Contains(err.Error(), c[1]) {
			t.Errorf("wrong error: %s\n%v", c[0], err)
		}
	}
}
