package main

// Programs with interfaces, bounds on type parameters, frozen memory, embedded fields and
// methods of generic types.

import (
	"strings"
	"testing"
)

const interfacesHead = `package p
import ("fmt"; "sync"; "errors")
pure type I interface { M() }
pure type Reader interface { Read(p []byte) (n int, err error) preserves owns(self) && owns(p) ensures 0 <= n && n <= len(p) }
pure type Sized interface { pure Size() int ensures 0 <= result }
pure type RS interface { Reader; Sized }
pure type P struct { X int }
pure type Q struct { N int }
pure type C struct { mu sync.Mutex; n int }
pure type E struct { Msg string }
checked func (p *P) M() requires reads(p) { fmt.Println(p.X) }
checked func (q *Q) M() preserves owns(q) { q.N++ }
checked func (q *Q) Read(p []byte) (n int, err error) preserves owns(q) && owns(p) ensures 0 <= n && n <= len(p) { q.N++; if len(p) > 0 { p[0] = 1; return 1, nil }; return 0, nil }
checked func (p P) Read(b []byte) (int, error) { return len(b) + 1, nil }
checked func (c *C) M() requires shared(c) { c.mu.Lock(); c.n++; c.mu.Unlock() }
checked func (e E) Error() string { return e.Msg }
checked func (e E) M() { }
pure func (e E) Size() int ensures 0 <= result { return len(e.Msg) }
pure func (p P) Size() int { return p.X }
checked func use(i I) { if i != nil { i.M() } }
checked func fill(r Reader, p []byte) (int, error) preserves owns(r) && owns(p) requires r != nil { return r.Read(p) }
checked func set(v any) preserves owns(v) { if p, ok := v.(*P); ok { p.X = 5 } }
checked func NewC() *C ensures shared(result) { return &C{} }
var ( _ = errors.New; _ sync.Mutex; _ = fmt.Sprint )
`

func TestInterfaces(t *testing.T) {
	for _, src := range []string{
		`checked func F() { p := &P{X: 1}; use(p); fmt.Println(p.X); assert p.X == 1 }`,
		`checked func F() { p := &P{X: 1}; use(p); go use(p); use(p) }`,
		`checked func F() { q := &Q{}; b := make([]byte, 3); n, _ := fill(q, b); q.N = 3; fmt.Println(n) }`,
		`checked func F() { use(NewC()) }`,
		`checked func F() { c := NewC(); use(c); go use(c); c.M() }`,
		`checked func F() error { return E{"a"} }`,
		`checked func F() error { return &E{"a"} }`,
		`checked func F(err error) string { if e, ok := err.(E); ok { return e.Msg }; return "" }`,
		`checked func F(err error) string { if e, ok := err.(*E); ok { return e.Msg }; return "" }`,
		`checked func F() { var i any = 3; n := i.(int); assert n == 3; _, ok := i.(string); assert !ok }`,
		`checked func F(i any) int { switch v := i.(type) { case int: return v; case string: return len(v); case nil: return 0; case *P: return v.X; case bool, uint8: return 7; default: fmt.Println(v); return 1 } }`,
		`checked func F() { p := &P{X: 1}; set(p); p.X = 2; set(p) }`,
		`checked func F() { var i I; assert i == nil; i = &P{}; assert i != nil }`,
		`checked func F(i I) { if s, ok := i.(Sized); ok { assert 0 <= s.Size() } }`,
		`checked func F(xs []any) { for _, x := range xs { fmt.Println(x) }; m := map[string]any{"a": 1, "b": "c"}; if v, ok := m["a"].(int); ok { fmt.Println(v) } }`,
		`checked func F(err error) { if err == errors.New("x") { return } }`,
		`pure type S struct { V any; R I }; checked func F() { s := S{V: 1, R: E{"x"}}; s.R.M(); t := &S{}; t.V = "x"; fmt.Println(t.V) }`,
		`checked func F() (v any, err error) { return 1, nil }; checked func G() { v, err := F(); if err == nil { fmt.Println(v) } }`,
		`checked func F(r Reader) preserves owns(r) requires r != nil { b := make([]byte, 2); for i := 0; i < 3; i++ { n, err := r.Read(b); fmt.Println(n, err) } }`,
		`checked func F(v any) preserves owns(v) { switch p := v.(type) { case *P: p.X = 3; case *Q: p.N = 1 } }`,
		`checked func F() (r Reader) ensures owns(r) { return &Q{} }; checked func G() { r := F(); b := make([]byte, 1); r.Read(b) }`,
		`checked func F(r Reader) requires reads(r) { fmt.Println(r) }`,
		`checked func F(v any) preserves owns(v) { fmt.Println(v) }`,
		`checked func F(xs []int) { var v any = xs; fmt.Println(v) }`,
	} {
		if err := goCheck(interfacesHead + src); err != nil && !unused(err) {
			t.Errorf("%s\n%v", src, err)
		}
	}
	for _, c := range [][2]string{
		{`checked func F() { p := &P{X: 1}; use(p); p.X = 2 }`, `can't write to p any more: it was put in an interface on lin`},
		{`checked func F() { p := &P{X: 1}; var i I = p; p.X = 2; use(i) }`, `can't write to p any more: it was put in an interface on lin`},
		{`checked func F() { p := P{X: 1}; use(&p); p.X = 2 }`, `can't write to p any more: it was put in an interface on lin`},
		{`checked func F(p *P) requires reads(p) { use(p) }`, `can't prove that p may go into an interface (I) that everybo`},
		{`checked func F(p *P) preserves owns(p) { use(p) }`, `can't prove what is ensured here: owns(p)`},
		{`checked func F(p *P) { use(p) }`, `can't prove that this pointer isn't nil. In an interface, it`},
		{`checked func F() { use(&Q{}) }`, `*Q can't be used as I, because its method M doesn't do witho`},
		{`checked func F(i I) { i.M() }`, `can't prove what I.M requires`},
		{`checked func F() { var p *P; use(p) }`, `can't prove that this pointer isn't nil. In an interface, it`},
		{`checked func F() { b := make([]byte, 1); fill(P{X: 1}, b) }`, `P can't be used as Reader, because its method Read doesn't k`},
		{`checked func F() { q := &Q{}; b := make([]byte, 3); go fill(q, b); q.N = 3 }`, `a goroutine can't own a slice or a map yet, so it can't writ`},
		{`checked func F() { q := &Q{}; b := make([]byte, 3); fill(q, b); assert q.N == 0 }`, `can't prove this`},
		{`checked func F() { q := &Q{N: 2}; var x any = q; q.N = 3; fmt.Println(x) }`, `can't write to q any more: it was put in an interface on lin`},
		{`checked func F(r Reader) requires owns(r) && r != nil { var x any = r; b := make([]byte, 1); r.Read(b); fmt.Println(x) }`, `can't prove what Reader.Read requires: owns(r)`},
		{`checked func F(r Reader) any preserves owns(r) { return r }`, `can't prove what is ensured here: owns(r)`},
		{`checked func F(v any) any preserves owns(v) { return v }`, `can't prove what is ensured here: owns(v)`},
		{`checked func F(v any) preserves owns(v) { go func() { fmt.Println(v) }() }`, `possible race: can't prove what is ensured here: owns(v)`},
		{`checked func F(v any) requires reads(v) { p, ok := v.(*P); if ok { p.X = 3 } }`, `this func may only read (if the type in v == "*P" { v.(*P) }`},
		{`checked func F(v any) { p, ok := v.(*P); if ok { p.X = 3 } }`, `can't write to (if the type in v == "*P" { v.(*P) } else { n`},
		{`checked func F(v any) { p, _ := v.(*P); fmt.Println(p.X) }`, `can't prove that (if the type in v == "*P" { v.(*P) } else {`},
		{`checked func F(v any) int { return v.(int) }`, `can't prove that this is a int. Otherwise this panics, and w`},
		{`checked func F(v any) { n, ok := v.(int); assert !ok }`, `can't prove this`},
		{`checked func F(v any) { n, ok := v.(int); assert ok || n == 1 }`, `can't prove this`},
		{`checked func F() { var v any = 3; s := v.(string) }`, `can't prove that this is a string. Otherwise this panics, an`},
		{`pure type D struct { X int }; checked func F() { var v any = D{1}; s := v.(P) }`, `can't prove that this is a P. Otherwise this panics, and wit`},
		{`pure type G int; checked func F() { var v any = G(1); _, ok := v.(int); assert ok }`, `can't prove this`},
		{`checked func F() { var s Sized = P{X: -1}; assert s.Size() >= 0 }`, `P can't be used as Sized, because its method Size doesn't ke`},
		{`checked func F() { p := &P{X: 1}; for i := 0; i < 2; i++ { p.X = i; use(p) } }`, `can't prove that the next round of this loop still holds p`},
		{`checked func F() { p := &P{X: 1}; for i := 0; i < 2; i++ { use(p) } }`, `can't prove that the next round of this loop still holds p`},
		{`checked func F() { xs := []any{1}; xs[0] = &P{}; p := xs[0].(*P); p.X = 3 }`, `can't write to p any more: it was put in an interface on lin`},
		{`checked func F() { p := &P{}; xs := []any{p}; p.X = 3; fmt.Println(xs) }`, `can't write to p any more: it was put in an interface on lin`},
		{`checked func F() { p := &P{}; m := map[string]any{"a": p}; p.X = 3; fmt.Println(m) }`, `can't write to p any more: it was put in an interface on lin`},
		{`checked func F() { p := &P{}; ch := make(chan any, 1); ch <- p; p.X = 3; <-ch }`, `can't write to p any more: it was put in an interface on lin`},
		{`pure type S struct { V any }; checked func F() { p := &P{}; s := S{V: p}; p.X = 3; fmt.Println(s) }`, `can't write to p any more: it was put in an interface on lin`},
		{`pure type S struct { V any }; checked func F(s *S) preserves owns(s) { p := &P{}; s.V = p; p.X = 3 }`, `can't write to p any more: it was put in an interface on lin`},
		{`checked func F() any { p := &P{}; defer func() { p.X = 3 }(); return p }`, `can't write to p any more: it was put in an interface on lin`},
		{`checked func F() { set(1); set(P{}); p := &P{X: 1}; set(p); assert p.X == 1 }`, `can't prove this`},
		{`checked func F() { p := &P{X: 1}; use(p); set(p) }`, `can't prove what set requires: owns(p)`},
		{`checked func F() { q := &Q{N: 1}; q.M(); use(q) }`, `*Q can't be used as I, because its method M doesn't do witho`},
		{`checked func F(i I) { r := i.(Reader); b := make([]byte, 1); r.Read(b) }`, `I and Reader differ in who may use the memory in them, so th`},
		{`pure type W interface { Read(p []byte) (n int, err error) requires len(p) > 5 }; checked func F(w W) { var r Reader = w }`, `W can't be used as Reader, because its method Read doesn't k`},
		{`pure type V struct { X float64 }; checked func (v V) Error() string { return "" }; checked func F(err error) { if err == errors.New("x") { return } }; checked func G() { F(V{1}) }`, `this compares two interfaces, and somewhere a V is put in on`},
		{`pure type V struct { X []int }; checked func (v V) Error() string { return "" }; checked func F(err error) { if err == errors.New("x") { return } }; checked func G() { F(V{nil}) }`, `this compares two interfaces, and somewhere a V is put in on`},
		{`checked func F() { xs := []int{1}; var v any = xs; xs[0] = 2; fmt.Println(v) }`, `can't write to xs any more, because it's used as a value on`},
		{`checked func F(v any) { xs, ok := v.([]int); if ok && len(xs) > 0 { xs[0] = 1 } }`, `can't write to xs, because others may have it. Use a slice m`},
		{`checked func F(v any) { switch x := v.(type) { case int, string: assert x != v; } }`, `can't prove this`},
		{`checked func F(c *C) { use(c) }`, `can't prove that this pointer isn't nil. In an interface, it`},
		{`checked func F() { c := &C{}; use(c); c.mu.Lock(); use(c); c.mu.Unlock() }`, `possible deadlock: these can all wait for each other`},
		{`checked func F(c *C) requires shared(c) { c.mu.Lock(); var i I = c; i.M(); c.mu.Unlock() }`, `possible deadlock: these can all wait for each other`},
		{`checked func use2(i I) requires i != nil { i.M() }; checked func F(c *C) requires shared(c) { c.mu.Lock(); use2(c); c.mu.Unlock() }`, `possible deadlock: these can all wait for each other`},
		{`pure type D struct { c *C; mu sync.Mutex }; checked func (d *D) M() requires shared(d) { d.mu.Lock(); d.mu.Unlock() }; checked func F(d *D, i I) requires shared(d) && i != nil { d.mu.Lock(); i.M(); d.mu.Unlock() }; checked func G(d *D) requires shared(d) { F(d, d) }`, `possible deadlock: these can all wait for each other`},
		{`checked func use2(i I) requires i != nil { i.M() }; checked func F() { c := &C{}; c.mu.Lock(); c.n = 1; use2(c); c.mu.Unlock() }`, `possible deadlock: these can all wait for each other`},
		{`checked func F(c *C) requires shared(c) { var v any = c; fmt.Println(v) }`, `this could print what is behind a *C, which somewhere is put`},
		{`checked func F(r Reader) { fmt.Println(r) }`, `fmt.Println could look at what is in r, but this func can't`},
		{`checked func F(x, y any) bool { return x == y }; checked func G() { F([]int{1}, 2) }`, `this compares two interfaces, and somewhere a []int is put i`},
	} {
		err := goCheck(interfacesHead + c[0])
		if err == nil || unused(err) {
			t.Errorf("accepted: %s", c[0])
		} else if !strings.Contains(err.Error(), c[1]) {
			t.Errorf("wrong error: %s\n%v", c[0], err)
		}
	}
}

const boundsHead = `package p
import ("fmt"; "cmp"; "errors")
checked func Index[T comparable](s []T, x T) int
	ensures result < len(s)
	ensures result < 0 || s[result] == x
{
	for i, v := range s { if v == x { return i } }
	return -1
}
pure func Max[T cmp.Ordered](a, b T) T { if a < b { return b }; return a }
pure type Pair[K comparable, V any] struct { Key K; Val V }
pure type F struct { X float64 }
pure type G struct { X int }
var ( _ = errors.New; _ = cmp.Less[int]; _ = fmt.Sprint )
`

func TestBounds(t *testing.T) {
	for _, src := range []string{
		`checked func H() { i := Index([]int{10, 20}, 15); fmt.Println(i); fmt.Println(Index([]string{"a"}, "b"), Index([]G{{1}}, G{2})) }`,
		`checked func H() { assert Max(1, 2) == 2; assert Max[int](3, 2) == 3; x := Max(1.5, 2.5); assert x == 2.5; fmt.Println(Max("a", "b")) }`,
		`checked func H[T comparable](a T) int { return Index([]T{a}, a) }`,
		`checked func H() { p := Pair[string, int]{Key: "a", Val: 1}; assert p.Val == 1 }`,
		`checked func H[K comparable, V any](m map[K]V, k K) bool { _, ok := m[k]; return ok }`,
		`pure func Min[T cmp.Ordered](a, b T) T { if a <= b { return a }; return b }; checked func H(x, y int) { assert Min(x, y) <= x }`,
		`checked func H[T cmp.Ordered](xs []T) bool { for i := 1; i < len(xs); i++ { if xs[i] < xs[i-1] || xs[i] == xs[0] || xs[i] >= xs[0] { return false } }; return true }`,
	} {
		if err := goCheck(boundsHead + src); err != nil && !unused(err) {
			t.Errorf("%s\n%v", src, err)
		}
	}
	for _, c := range [][2]string{
		{`checked func H() { fmt.Println(Index([]float64{1}, 1)) }`, `float64 can't be used where this needs a comparable type her`},
		{`checked func H() { fmt.Println(Index([]F{{1}}, F{1})) }`, `F can't be used where this needs a comparable type here: it`},
		{`checked func H(err error) { fmt.Println(Index([]error{err}, err)) }`, `error can't be used where this needs a comparable type here:`},
		{`checked func H() { fmt.Println(Index([][]int{{1}}, []int{1})) }`, `[]int can't be used where this needs a comparable type here:`},
		{`checked func H[T any](a T) int { return Index([]T{a}, a) }`, `T can't be used where this needs a comparable type here: it'`},
		{`checked func H[T any](a, b T) bool { return a == b }`, `a == that gives a bool compares ints, bools, strings, errors`},
		{`checked func H[T any](a, b T) bool { return a < b }`, `type mismatch`},
		{`checked func H[T comparable](a, b T) bool { return a < b }`, `< doesn't work on a T, unless it's declared as [T cmp.Ordere`},
		{`checked func H() { fmt.Println(Max(G{1}, G{2})) }`, `G has no order, and this needs cmp.Ordered`},
		{`checked func H[T cmp.Ordered](a, b T) { assert a < b || a == b || b < a }`, `can't prove this`},
		{`checked func H[T cmp.Ordered](a, b T) T { return a + b }`, `+ doesn't work on a T here`},
		{`checked func H() { p := Pair[float64, int]{Key: 1, Val: 1}; fmt.Println(p.Val) }`, `float64 can't be used where this needs a comparable type her`},
		{`checked func H() { assert Max(1, 2) == 1 }`, `can't prove this`},
		{`checked func H[T cmp.Ordered](a T) int { return Index([]T{a}, a) }`, `T can't be used where this needs a comparable type here: it'`},
	} {
		err := goCheck(boundsHead + c[0])
		if err == nil || unused(err) {
			t.Errorf("accepted: %s", c[0])
		} else if !strings.Contains(err.Error(), c[1]) {
			t.Errorf("wrong error: %s\n%v", c[0], err)
		}
	}
}

const frozenHead = `package p
import "fmt"
pure type Tree struct { Left *Tree; Value int; Right *Tree } requires (Left == nil || frozen(Left)) && (Right == nil || frozen(Right))
pure type List[T any] struct { next *List[T]; val T }
pure type Node struct { Kids []Node; N int }
pure type Dep struct { N *int; M int } requires N == nil || owns(N)
var _ = fmt.Sprint
`

func TestFrozen(t *testing.T) {
	for _, src := range []string{
		`checked func Sum(t *Tree) int requires t == nil || frozen(t) { if t == nil { return 0 }; return Sum(t.Left) + t.Value + Sum(t.Right) }`,
		`checked func Three(t *Tree) int requires frozen(t) { if t.Left != nil && t.Left.Right != nil { return t.Left.Right.Value }; return 0 }`,
		`checked func Insert(t *Tree, v int) *Tree requires t == nil || frozen(t) ensures frozen(result) { if t == nil { return &Tree{nil, v, nil} }; if v < t.Value { return &Tree{Insert(t.Left, v), t.Value, t.Right} }; return &Tree{t.Left, t.Value, Insert(t.Right, v)} }`,
		`checked func F(t *Tree) requires t == nil || frozen(t) { go G(t); G(t) }; checked func G(t *Tree) requires t == nil || frozen(t) { if t != nil { G(t.Left); fmt.Println(t.Value); G(t.Right) } }`,
		`checked func F() { l := &List[int]{nil, 3}; m := &List[int]{l, 4}; if m.next != nil { fmt.Println(m.val) } }`,
		`checked func F() { l := Node{nil, 3}; m := Node{[]Node{l}, 4}; assert m.Kids[0].N == 3 }`,
		`checked func F(d *Dep) requires frozen(d) { if d.N != nil { fmt.Println(*d.N) } }`,
		`checked func F() { n := 3; d := &Dep{&n, 1}; *d.N = 4; var v any = d; fmt.Println(*d.N, v) }`,
		`checked func F(p *Dep) preserves owns(p) { if p.N != nil { *p.N = *p.N + 1 } }`,
		`checked func F(l, r *Tree) *Tree requires frozen(l) && frozen(r) ensures frozen(result) { t := &Tree{l, 1, r}; t.Value = 3; t.Left = r; return t }`,
		`checked func F(v any) { if d, ok := v.(*Dep); ok { if d.N != nil { fmt.Println(*d.N) } } }`,
		`pure type X struct { n int }; checked func (x *X) Put() preserves owns(x) { x.n++ }; pure type Wr interface { Put() preserves owns(self) }; pure type V struct { N int; B X }; checked func W(w Wr) preserves owns(w) requires w != nil { w.Put() }; checked func F(v *V) preserves owns(v) { W(&v.B); p := &v.B; W(p); v.N++ }`,
	} {
		if err := goCheck(frozenHead + src); err != nil && !unused(err) {
			t.Errorf("%s\n%v", src, err)
		}
	}
	for _, c := range [][2]string{
		{`checked func F(t *Tree) int requires frozen(t) { return t.Left.Value }`, `need  *t.Left != nil`},
		{`checked func F(t *Tree) requires frozen(t) { t.Value = 1 }`, `can't write to t any more: it's frozen, so others may look a`},
		{`checked func F(t *Tree) requires frozen(t) { if t.Left != nil { t.Left.Value = 1 } }`, `can't write through *t.Left, because it's from a field that says frozen(...)`},
		{`checked func F(t *Tree) preserves owns(t) { if t.Left != nil { t.Left.Value = 1 } }`, `can't write through t.Left, because it's from a field that says frozen(...)`},
		{`checked func F(t *Tree) requires owns(t) ensures frozen(t) { }; checked func G() { t := &Tree{nil, 1, nil}; F(t); t.Value = 2 }`, `can't write to t any more: it's frozen, so others may look a`},
		{`checked func F(t *Tree) requires t == nil || frozen(t) { fmt.Println(t.Value) }`, `can't prove that t may be read here`},
		{`pure type L struct { next *L } requires next == nil || owns(next)`, `a L that owns another one, which owns another one, isn't sup`},
		{`pure type L struct { next L }`, `a L can't be part of another one here, but a pointer to one`},
		{`pure type L struct { f func(L) int }`, `a L can't be part of another one here, but a pointer to one`},
		{`checked func F() { n := 3; d := &Dep{&n, 1}; var v any = d; *d.N = 4; fmt.Println(v) }`, `can't write to n any more: it was put in an interface on lin`},
		{`checked func F() { n := 3; d := &Dep{&n, 1}; var v any = d; n = 4; fmt.Println(v) }`, `can't write to n any more: it was put in an interface on lin`},
		{`checked func F(d *Dep) requires frozen(d) { if d.N != nil { *d.N = 4 } }`, `can't prove that *d.N may be written to here`},
		{`checked func F(d *Dep) requires frozen(d) { fmt.Println(*d.N) }`, `can't prove that *d.N may be read here`},
		{`checked func F(v any) { if d, ok := v.(*Dep); ok { fmt.Println(*d.N) } }`, `can't prove that *(v.(*Dep)).N may be read here`},
		{`checked func F(a, b *Tree) requires frozen(a) && frozen(b) && a.Value == 1 { assert b.Value == 1 }`, `can't prove this`},
		{`checked func F(a *Dep) requires owns(a) { var v any = a; if a.N != nil { *a.N = 1 }; fmt.Println(v) }`, `can't write to a.N any more: it was put in an interface on l`},
		{`checked func F(a *Dep) requires reads(a) { var v any = a; fmt.Println(v) }`, `can't prove that a may go into an interface (any) that every`},
		{`pure type V struct { N int }; checked func Set(v any) preserves owns(v) { }; checked func F(v *V) preserves owns(v) { v.N = 1; Set(&v.N); assert v.N == 1 }`, `can't prove this`},
		{`pure type V struct { N int }; checked func Id(x any) any { return x }; checked func F(v *V) preserves owns(v) { x := Id(&v.N); v.N = 2; _ = x }`, `can't prove that &v.N may go into an interface (any)`},
		{`pure type V struct { N int }; checked func Fr(p *int) requires owns(p) ensures frozen(p) { var x any = p; _ = x }; checked func F(v *V) preserves owns(v) { Fr(&v.N); v.N = 2 }`, `Fr keeps this pointer, or doesn't say that it gives it back`},
		{`pure type V struct { N int }; checked func Two(x any, v *V) preserves owns(x) && owns(v) { }; checked func F(v *V) preserves owns(v) { Two(&v.N, v) }`, `can't prove what Two requires: owns(v)`},
	} {
		err := goCheck(frozenHead + c[0])
		if err == nil || unused(err) {
			t.Errorf("accepted: %s", c[0])
		} else if !strings.Contains(err.Error(), c[1]) {
			t.Errorf("wrong error: %s\n%v", c[0], err)
		}
	}
}

const embeddedHead = `package p
import ("fmt"; "sync"; "errors"; "strings"; "io"; "os")
pure type Base struct { ID int; Name string }
checked func (b *Base) Rename(s string) preserves owns(b) ensures b.Name == s { b.Name = s }
checked func (b Base) Label() string { return b.Name }
pure type User struct { Base; Age int }
pure type Named interface { Label() string }
pure type W struct { io.Writer; n int } requires Writer != nil && owns(Writer)
pure type Safe struct { sync.Mutex; n int }
pure type Two struct { Base; Other }
pure type Other struct { ID int; X int }
pure type Deep struct { User; Z int }
pure type ErrX struct { Code int }
checked func (e *ErrX) Error() string requires reads(e) { return fmt.Sprint(e.Code) }
var ( _ = errors.New; _ = strings.ToUpper; _ = io.EOF; _ = os.Stdout; _ sync.Mutex; _ = fmt.Sprint )
`

func TestEmbedded(t *testing.T) {
	for _, src := range []string{
		`checked func F() { u := User{Base{1, "a"}, 30}; assert u.ID == 1; assert u.Base.Name == "a"; u.ID = 5; assert u.ID == 5; assert u.Base.ID == 5 }`,
		`checked func F() { u := &User{Base: Base{1, "a"}}; u.Rename("b"); assert u.Name == "b"; fmt.Println(u.Label()) }`,
		`checked func F(u *User) preserves owns(u) { u.Rename("b"); u.ID++; p := &u.ID; *p = 3; assert u.ID == 3 }`,
		`checked func G(n Named) requires n != nil { fmt.Println(n.Label()) }; checked func F() { G(User{}); G(Deep{}); G(Base{}) }`,
		`checked func F() { d := Deep{}; d.Name = "x"; d.User.Base.ID = 2; assert d.Name == "x" && d.ID == 2 }`,
		`checked func (s *Safe) Inc() requires shared(s) { s.Lock(); s.n++; s.Unlock() }`,
		`checked func (s *Safe) Inc() requires shared(s) { s.Lock(); defer s.Unlock(); s.n++ }`,
		`checked func F() { var sb strings.Builder; sb.WriteString("a"); fmt.Fprintf(&sb, "x%d", 1); fmt.Println(sb.String()) }`,
		`checked func F() { w := &W{Writer: os.Stdout}; fmt.Fprintln(w.Writer, "a"); w.n++ }`,
		`checked func F() { w := &W{Writer: os.Stdout}; w.Write([]byte("a")); w.n++ }`,
		`checked func F() { t := Two{}; assert t.X == 0; fmt.Println(t.Base.ID) }`,
		`checked func F() { fmt.Fprintln(os.Stderr, "a"); go fmt.Fprintln(os.Stdout, "b") }`,
		`checked func F() { u := User{}; f := u.Label; s := f(); fmt.Println(s) }`,
		`checked func G(f func() string) requires calls(f) { s := f(); fmt.Println(s) }; checked func F() { u := User{}; G(u.Label) }`,
		`checked func F(err error) { var e *ErrX; if errors.As(err, &e) { fmt.Println(e.Code) } }`,
		`checked func F(r io.Reader) requires r != nil preserves owns(r) { b, err := io.ReadAll(r); if err != nil { return }; fmt.Println(len(b)) }`,
		`pure type Stack[T any] struct { xs []T }; checked func (s *Stack[T]) Push(x T) preserves owns(s) { s.xs = append(s.xs, x) }; checked func F() { s := &Stack[int]{}; s.Push(1) }`,
		`pure type HF func(int) int; checked func (f HF) Do(x int) int requires f != nil { return f(x) }`,
		`checked func F(err error) { e := &ErrX{1}; q := e; if errors.As(err, &e) { fmt.Println(e.Code) } else { assert e == q } }`,
		`checked func G(f func(string)) requires calls(f) { f("a") }; checked func F() { b := &Base{}; G(b.Rename); fmt.Println(b.Name) }`,
		`checked func Inc(p *int) bool preserves owns(p) ensures *p == old(*p) + 1 { *p = *p + 1; return true }; checked func F() { n := 0; if n == 0 && Inc(&n) { assert n == 1 } else { assert n == 1 } }`,
		`checked func Inc(p *int) bool preserves owns(p) ensures *p == old(*p) + 1 { *p = *p + 1; return true }; checked func F() { n := 0; if !Inc(&n) || Inc(&n) { assert n == 1 || n == 2 } }`,
		`checked func F(err error) string { var e *ErrX; if err != nil && !errors.As(err, &e) { return "" } else if e != nil { return fmt.Sprint(e.Code) }; return "a" }`,
		`checked func F(b bool) { u := User{Base: Base{1, "a"}}; if b { u.ID = 2 }; f := u.Rename; f("x"); f("y") }`,
		`checked func F(b bool, n int) { w := Base{1, "a"}; for i := 0; i < n; i++ { f := w.Rename; f("x"); if b { w.ID++ } }; f := w.Rename; f("z") }`,
	} {
		if err := goCheck(embeddedHead + src); err != nil && !unused(err) {
			t.Errorf("%s\n%v", src, err)
		}
	}
	for _, c := range [][2]string{
		{`checked func F() { t := Two{}; fmt.Println(t.ID) }`, `ID could be about Base or Other, so write out which`},
		{`checked func F(u *User) requires reads(u) { u.Rename("b") }`, `can't prove what Base.Rename requires: owns(u.Base)`},
		{`checked func F(s *Safe) requires shared(s) { s.n++ }`, `possible race: can't prove that s may be written to here`},
		{`checked func F(s *Safe) requires shared(s) { s.Lock(); s.Lock() }`, `deadlock: s.Mutex is already locked here, since it was locke`},
		{`checked func F(s *Safe) requires shared(s) { s.Lock(); s.n = 1 }`, `s.Mutex is still locked here`},
		{`checked func F(u User) { u.Rename("b"); assert u.Name == "a" }`, `can't prove this`},
		{`checked func F(u User) { fmt.Println(u.Foo) }`, `User has no field Foo`},
		{`checked func F(w *W) requires reads(w) { w.Write(nil) }`, `nil has no type of its own, so it can only be used where a p`},
		{`checked func F() { w := &W{}; w.n++; G(w) }; checked func G(w *W) requires owns(w) { }`, `can't prove what W requires`},
		{`checked func F() { *os.Stdout = os.File{} }`, `os.Stdout can be used by several goroutines at once, so it c`},
		{`checked func F(w io.Writer) requires w != nil { fmt.Fprintln(w, "x") }`, `can't prove what fmt.Fprintln requires: owns(w)`},
		{`checked func F() { var sb strings.Builder; go fmt.Fprintf(&sb, "x%d", 1); fmt.Println(sb.String()) }`, `possible race: can't prove what strings.Builder.String requi`},
		{`checked func F(a, b image.RGBA) bool { return a == b }`, `undefined: image`},
		{`checked func G(f func(string)) { f("a") }; checked func F() { b := &Base{}; G(b.Rename); fmt.Println(b.Name) }`, `can't prove that this func isn't nil`},
		{`checked func F() { u := User{Base: Base{1, "a"}}; f := u.Label; u.Name = "b"; assert f() == "b" }`, `this func may give another answer each time, so it can't be`},
		{`checked func F(err error) { var e *ErrX; if errors.As(err, &e) { e.Code = 1 } }`, `can't write to (e after errors.As) any more: it's frozen, so`},
		{`checked func F(err error) { var e *ErrX; errors.As(err, &e); fmt.Println(e.Code) }`, `can't prove that (e after errors.As) may be read here`},
		{`checked func F(err error) { var e ErrX; errors.As(err, &e) }`, `errors.As panics here, because only a *ErrX has the method E`},
		{`checked func F(err error) { var e *Base; errors.As(err, &e) }`, `errors.As panics here, because *Base has no method Error`},
		{`checked func F(err error) { e := &ErrX{1}; f := e; if errors.As(err, &e) { assert e == f } }`, `can't prove this`},
		{`checked func Inc(p *int) bool preserves owns(p) ensures *p == old(*p) + 1 { *p = *p + 1; return true }; checked func F() { n := 0; if n == 0 && Inc(&n) { assert n == 0 } }`, `can't prove this`},
		{`checked func Inc(p *int) int preserves owns(p) ensures *p == old(*p) + 1 { *p = *p + 1; return *p }; checked func F() { n := 0; if n == Inc(&n) { assert n == 0 } }`, `Inc can change memory, so give the call a line of its own: x`},
		{`checked func Inc(p *int) bool preserves owns(p) ensures *p == old(*p) + 1 { *p = *p + 1; return true }; checked func F() { n := 0; if Inc(&n) { }; assert n == 0 }`, `can't prove this`},
		{`checked func Inc(p *int) bool preserves owns(p) ensures *p == old(*p) + 1 { *p = *p + 1; return true }; checked func F() { n := 0; for i := 0; i < 3; i++ { if Inc(&n) { } }; assert n == 0 }`, `can't prove this`},
		{`checked func Inc(p *int) bool preserves owns(p) ensures *p == old(*p) + 1 { *p = *p + 1; return true }; checked func F(b bool) { n := 0; if b || Inc(&n) { assert n == 0 } }`, `can't prove this`},
	} {
		err := goCheck(embeddedHead + c[0])
		if err == nil || unused(err) {
			t.Errorf("accepted: %s", c[0])
		} else if !strings.Contains(err.Error(), c[1]) {
			t.Errorf("wrong error: %s\n%v", c[0], err)
		}
	}
}

const genericMethodsHead = `package p
import "fmt"
var _ = fmt.Sprint
`

func TestGenericMethods(t *testing.T) {
	for _, src := range []string{
		`pure type Stack[T any] struct { xs []T }; checked func (s *Stack[T]) Push(x T) preserves owns(s) { s.xs = append(s.xs, x) }; checked func F() { s := &Stack[int]{}; s.Push(1); s.Push(2) }`,
		`pure type Opt[T any] struct { V T; OK bool }; pure func (o Opt[T]) Or(x T) T { if o.OK { return o.V }; return x }; checked func F() { o := Opt[int]{3, true}; assert o.Or(4) == 3; fmt.Println(o.Or(4)) }`,
		`pure type Set[K comparable] struct { m map[K]bool } requires m != nil; checked func (s *Set[K]) Has(k K) bool requires reads(s) { return s.m[k] }; checked func (s *Set[K]) Add(k K) preserves owns(s) { s.m[k] = true }; checked func F() { s := &Set[string]{m: map[string]bool{}}; s.Add("a"); fmt.Println(s.Has("a")) }`,
		`pure type List[T any] struct { next *List[T]; val T } requires next == nil || frozen(next); checked func (l *List[T]) Len() int requires l == nil || frozen(l) { if l == nil { return 0 }; return 1 + l.next.Len() }; checked func (l *List[T]) Push(x T) *List[T] requires l == nil || frozen(l) ensures frozen(result) { return &List[T]{l, x} }; checked func F() { var l *List[int]; l = l.Push(1).Push(2); fmt.Println(l.Len()) }`,
		`pure type S[T any] struct { V T }; checked func (s S[T]) Get() T { return s.V }; pure type G interface { Get() int }; checked func H(g G) requires g != nil { fmt.Println(g.Get()) }; checked func F() { H(S[int]{3}) }`,
	} {
		if err := goCheck(genericMethodsHead + src); err != nil && !unused(err) {
			t.Errorf("%s\n%v", src, err)
		}
	}
	for _, c := range [][2]string{
		{`pure type Set[K comparable] struct { m map[K]bool } requires m != nil; checked func F() { s := &Set[float64]{m: map[float64]bool{}}; fmt.Println(len(s.m)) }`, `float64 can't be used where this needs a comparable type her`},
		{`pure type S[T any] struct { V T }; checked func (s S[T]) Get() T { return s.V }; pure type G interface { Get() int }; checked func H(g G) requires g != nil { fmt.Println(g.Get()) }; checked func F() { H(S[string]{"a"}) }`, `S[string].Get has other parameters or results than G.Get`},
	} {
		err := goCheck(genericMethodsHead + c[0])
		if err == nil || unused(err) {
			t.Errorf("accepted: %s", c[0])
		} else if !strings.Contains(err.Error(), c[1]) {
			t.Errorf("wrong error: %s\n%v", c[0], err)
		}
	}
}

// TestFreezesInLoop: each round puts the same pointer in an interface. Nobody may write to it from then on.
func TestFreezesInLoop(t *testing.T) {
	head := "package p\nimport \"fmt\"\n"
	for src, want := range map[string]string{
		`checked func F() int { n := 3; p := &n; for i := 0; i < 3; i++ { var v any = p; fmt.Println(v) }; assert *p == 3; return *p }`: "",
		`checked func F() { n := 3; p := &n; for i := 0; i < 3; i++ { *p = i; var v any = p; fmt.Println(v) } }`:                        "can't write to n any more: it was put in an interface on line 3",
		`checked func F() { n := 3; p := &n; for i := 0; i < 3; i++ { var v any = p; fmt.Println(v) }; *p = 4 }`:                        "can't write to n any more: it was put in an interface on line 3",
		`checked func F(p *int) preserves owns(p) { for i := 0; i < 3; i++ { var v any = p; fmt.Println(v) } }`:                         "can't prove what is ensured here: owns(p)",
	} {
		err := goCheck(head + src)
		if want == "" && err != nil || want != "" && (err == nil || !strings.Contains(err.Error(), want)) {
			t.Errorf("%s\n%v", src, err)
		}
	}
}

// TestComparesInterfaces: Go panics if it compares two url.Values in interfaces. They have no String, so they're never in a
// fmt.Stringer. But they can be in something else that is.
func TestComparesInterfaces(t *testing.T) {
	head := `package p
import ("fmt"; "net/url")
checked func Same(a, b fmt.Stringer) bool { return a == b }
`
	for src, fine := range map[string]bool{
		`checked func F() any { return url.Values{} }`:                                                  true,
		`checked func F() any { return url.Values{} }; checked func G(a, b any) bool { return a == b }`: false,
		`pure type Box struct { E any }; checked func (b Box) String() string { return "" }; checked func F() bool { return Same(Box{E: url.Values{}}, Box{E: url.Values{}}) }`: false,
	} {
		err := goCheck(head + src)
		if fine && err != nil || !fine && (err == nil || !strings.Contains(err.Error(), "this compares two interfaces, and somewhere a url.Values")) {
			t.Errorf("%s\n%v", src, err)
		}
	}
}
