package main

import (
	"fmt"
	"math"
	"math/rand/v2"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// guess makes up conditions together with whether they are true. Then all that is said is true at
// the same time, whatever the conditions are. So Z3 must never find a contradiction in it.
type guess struct {
	*rand.Rand
	bits   uint
	ints   []int64
	lists  [][]int64
	tables []map[int64]int64 // nil is nil
	texts  []string
	floats []float64
	exact  bool // only what Z3 knows exactly: no x*y, no bits, no lengths
}

// term is an expression and what it is. In a func, both depend on its arguments.
type term[T any] struct {
	v func(in []Value) Value
	x func(in []int64) T
}

func (g *guess) wrap(n int64) int64 {
	if g.bits == 32 {
		return int64(int32(n))
	}
	return n
}

func (g *guess) unsigned(n int64) uint64 {
	if g.bits == 32 {
		return uint64(uint32(n))
	}
	return uint64(n)
}

func newGuess(r *rand.Rand, bits uint) *guess {
	g := &guess{Rand: r, bits: bits}
	most := int64(1)<<(bits-1) - 1
	some := []int64{0, 1, 2, 3, 5, -1, -2, -7, 127, 128, 255, 256, 65535, 65536, most, most - 1, -most, -most - 1}
	for range 4 {
		g.ints = append(g.ints, some[r.IntN(len(some))])
	}
	for range 2 {
		var xs []int64
		for range r.IntN(4) {
			xs = append(xs, some[r.IntN(len(some))])
		}
		g.lists = append(g.lists, xs)
		var m map[int64]int64
		if r.IntN(4) > 0 {
			m = map[int64]int64{}
			for range r.IntN(4) {
				m[r.Int64N(4)] = some[r.IntN(len(some))]
			}
		}
		g.tables = append(g.tables, m)
		g.texts = append(g.texts, []string{"", "a", "b", "ab", "ba", "aab"}[r.IntN(6)])
	}
	for range 3 {
		g.floats = append(g.floats, []float64{0, math.Copysign(0, -1), 1, -1.5, 1e300, math.NaN(), math.Inf(1), math.Inf(-1), 5e-324}[r.IntN(9)])
	}
	if r.IntN(3) == 0 {
		g.lists[1] = g.lists[0]
	}
	if r.IntN(3) == 0 {
		g.tables[1] = g.tables[0]
	}
	return g
}

func fixed[T any](v Value, x T) term[T] {
	return term[T]{func([]Value) Value { return v }, func([]int64) T { return x }}
}

func variable[T any](kind, i int, x T) term[T] {
	n := kind*10 + i
	return fixed[T](VVar{n, fmt.Sprintf("x%d", n)}, x)
}

func op[A, B, T any](name string, a term[A], b term[B], f func(A, B) T) term[T] {
	return term[T]{func(in []Value) Value { return prim(name, a.v(in), b.v(in)) }, func(in []int64) T { return f(a.x(in), b.x(in)) }}
}

func (g *guess) number(depth, in int) term[int64] {
	if depth == 0 || g.IntN(4) == 0 {
		switch k := g.IntN(6); {
		case in > 0 && k < 3:
			i := g.IntN(in)
			return term[int64]{func(in []Value) Value { return in[i] }, func(in []int64) int64 { return in[i] }}
		case k == 0:
			n := []int64{0, 1, -1, 2, 3, 8, 10, 100, 255, 1000}[g.IntN(10)]
			return fixed[int64](VLit{n}, n)
		}
		i := g.IntN(len(g.ints))
		return variable(0, i, g.ints[i])
	}
	a, b := g.number(depth-1, in), g.number(depth-1, in)
	k := g.IntN(16)
	for g.exact && (k == 4 || k == 8 || k == 9 || k > 12) {
		k = g.IntN(16)
	}
	if g.exact && 5 <= k && k <= 7 {
		n := []int64{1, 2, 3, 10}[g.IntN(4)]
		b = fixed[int64](VLit{n}, n)
	}
	switch k {
	case 0, 1:
		return op("+", a, b, func(x, y int64) int64 { return g.wrap(x + y) })
	case 2, 3:
		return op("-", a, b, func(x, y int64) int64 { return g.wrap(x - y) })
	case 4:
		return op("*", a, b, func(x, y int64) int64 { return g.wrap(x * y) })
	case 5, 6, 7: // dividing by 0 gives nothing, so that is something else here
		name := []string{"/", "%", "u/", "u%"}[g.IntN(4)]
		zero := op("==", b, fixed[int64](VLit{int64(0)}, 0), func(x, y int64) bool { return x == y })
		return pickOne(zero, a, op(name, a, b, func(x, y int64) int64 {
			switch {
			case y == 0:
				panic("divided by 0")
			case name == "/":
				return g.wrap(x / y)
			case name == "%":
				return g.wrap(x % y)
			case name == "u/":
				return g.wrap(int64(g.unsigned(x) / g.unsigned(y)))
			}
			return g.wrap(int64(g.unsigned(x) % g.unsigned(y)))
		}))
	case 8, 9:
		name := []string{"&", "|", "^", "&^"}[g.IntN(4)]
		return op(name, a, b, func(x, y int64) int64 { v, _ := bitwise(name, x, y); return v })
	case 10:
		k := g.Int64N(12)
		name := []string{">>", "u>>"}[g.IntN(2)]
		return op(name, a, fixed[int64](VLit{k}, k), func(x, y int64) int64 {
			if name == ">>" {
				return x >> y
			}
			return g.wrap(int64(g.unsigned(x) >> y))
		})
	case 11, 12:
		name := []string{"int8", "uint8", "int16", "uint16", "int32", "uint32"}[g.IntN(6)]
		return term[int64]{func(in []Value) Value { return prim(cutTo+name, a.v(in)) }, func(in []int64) int64 {
			x := a.x(in)
			switch name {
			case "int8":
				return int64(int8(x))
			case "uint8":
				return int64(uint8(x))
			case "int16":
				return int64(int16(x))
			case "uint16":
				return int64(uint16(x))
			case "int32":
				return int64(int32(x))
			}
			return g.wrap(int64(uint32(x)))
		}}
	case 13:
		xs := g.list(depth-1, in)
		return term[int64]{func(in []Value) Value { return prim("len", xs.v(in)) }, func(in []int64) int64 { return int64(len(xs.x(in))) }}
	case 14:
		s := g.text(depth - 1)
		return term[int64]{func(in []Value) Value { return prim("len", s.v(in)) }, func(in []int64) int64 { return int64(len(s.x(in))) }}
	}
	m := g.table(depth-1, in)
	return term[int64]{func(in []Value) Value { return prim("len", m.v(in)) }, func(in []int64) int64 { return int64(len(m.x(in))) }}
}

func pickOne[T any](c term[bool], a, b term[T]) term[T] {
	return term[T]{func(in []Value) Value {
		return choose(c.v(in), func() Value { return a.v(in) }, func() Value { return b.v(in) })
	}, func(in []int64) T {
		if c.x(in) {
			return a.x(in)
		}
		return b.x(in)
	}}
}

func (g *guess) list(depth, in int) term[[]int64] {
	i := g.IntN(2)
	if depth <= 0 || g.IntN(3) > 0 {
		return variable(1, i, g.lists[i])
	}
	if g.IntN(3) == 0 {
		return pickOne(g.cond(depth-1, in), g.list(depth-1, in), g.list(depth-1, in))
	}
	n, f := g.Int64N(4), g.number(1, in+1)
	return term[[]int64]{func(in []Value) Value {
		return VPrim{Op: "build", Args: []Value{VLit{n}, VLam{"i", func(i Value) Value { return f.v(append(in[:len(in):len(in)], i)) }}}}
	}, func(in []int64) (xs []int64) {
		for i := range n {
			xs = append(xs, f.x(append(in[:len(in):len(in)], i)))
		}
		return xs
	}}
}

func (g *guess) table(depth, in int) term[map[int64]int64] {
	i := g.IntN(2)
	if depth <= 0 || g.IntN(3) == 0 {
		return variable(2, i, g.tables[i])
	}
	m, k, v := g.table(depth-1, in), g.number(depth-1, in), g.number(depth-1, in)
	switch g.IntN(6) {
	case 0:
		return fixed[map[int64]int64](prim("none", vInt), nil)
	case 1:
		return fixed(prim("empty", vInt), map[int64]int64{})
	case 2, 3:
		return term[map[int64]int64]{func(in []Value) Value { return prim("del", m.v(in), k.v(in), vInt) }, func(in []int64) map[int64]int64 {
			old := m.x(in)
			if old == nil {
				return nil
			}
			out := map[int64]int64{}
			for j, w := range old {
				if j != k.x(in) {
					out[j] = w
				}
			}
			return out
		}}
	}
	return term[map[int64]int64]{func(in []Value) Value { return prim("put", m.v(in), k.v(in), v.v(in), vInt) }, func(in []int64) map[int64]int64 {
		out := map[int64]int64{k.x(in): v.x(in)}
		for j, w := range m.x(in) {
			if j != k.x(in) {
				out[j] = w
			}
		}
		return out
	}}
}

func (g *guess) text(depth int) term[string] {
	if depth > 0 && g.IntN(2) == 0 {
		return op(opaque+"join", g.text(depth-1), g.text(depth-1), func(a, b string) string { return a + b })
	}
	if g.IntN(3) == 0 {
		s := []string{"", "a", "b", "ab"}[g.IntN(4)]
		return fixed[string](VLit{s}, s)
	}
	i := g.IntN(2)
	return variable(3, i, g.texts[i])
}

func (g *guess) float() term[float64] {
	if g.IntN(4) == 0 {
		x := []float64{1, -1.5, 1e300, 0.1}[g.IntN(4)]
		return fixed[float64](VLit{x}, x)
	}
	i := g.IntN(3)
	return variable(4, i, g.floats[i])
}

func sameTable(a, b map[int64]int64) bool {
	same := len(a) == len(b) && (a == nil) == (b == nil)
	for k, v := range a {
		w, ok := b[k]
		same = same && ok && v == w
	}
	return same
}

func (g *guess) cond(depth, in int) term[bool] {
	if depth > 0 && g.IntN(3) == 0 {
		return pickOne(g.cond(depth-1, in), g.cond(depth-1, in), g.cond(depth-1, in))
	}
	less := max(depth-1, 0)
	switch g.IntN(16) {
	case 12, 13:
		m, k := g.table(less, in), fixed[int64](VLit{int64(in)}, int64(in))
		return term[bool]{func(in []Value) Value { return prim("has", m.v(in), k.v(in), vInt) }, func(in []int64) bool { _, ok := m.x(in)[k.x(in)]; return ok }}
	case 14, 15: // what is known about lengths
		m, n := g.table(less, in), g.Int64N(3)
		return term[bool]{func(in []Value) Value { return prim("<=", prim("len", m.v(in)), VLit{n}) }, func(in []int64) bool { return int64(len(m.x(in))) <= n }}
	case 0, 1:
		return op("<", g.number(depth, in), g.number(depth, in), func(x, y int64) bool { return x < y })
	case 2:
		return op("<=", g.number(depth, in), g.number(depth, in), func(x, y int64) bool { return x <= y })
	case 3:
		return op("==", g.number(depth, in), g.number(depth, in), func(x, y int64) bool { return x == y })
	case 4:
		return op("u<", g.number(depth, in), g.number(depth, in), func(x, y int64) bool { return g.unsigned(x) < g.unsigned(y) })
	case 5:
		xs, ys := g.list(depth, in), g.list(depth, in)
		return term[bool]{func(in []Value) Value { return prim("same", xs.v(in), ys.v(in), vInt) }, func(in []int64) bool { return slices.Equal(xs.x(in), ys.x(in)) }}
	case 6:
		a, b := g.table(depth, in), g.table(depth, in)
		return term[bool]{func(in []Value) Value { return prim("alike", a.v(in), b.v(in), vInt, vInt) }, func(in []int64) bool { return sameTable(a.x(in), b.x(in)) }}
	case 7:
		return op("same", g.text(depth), g.text(depth), func(a, b string) bool { return a == b })
	case 8:
		name := []string{"f<", "f<=", "f=="}[g.IntN(3)]
		return op(name, g.float(), g.float(), func(x, y float64) bool {
			return name == "f<" && x < y || name == "f<=" && x <= y || name == "f==" && x == y
		})
	case 9: // what is there, if there is something
		k, c := g.number(less, in), g.cond(less, in+1)
		if g.IntN(2) == 0 {
			xs := g.list(depth, in)
			return term[bool]{func(in []Value) Value {
				return implies(isElement(false, xs.v(in), k.v(in), vInt), c.v(append(in[:len(in):len(in)], prim("at", xs.v(in), k.v(in)))))
			}, func(in []int64) bool {
				xs, k := xs.x(in), k.x(in)
				return k < 0 || k >= int64(len(xs)) || c.x(append(in[:len(in):len(in)], xs[k]))
			}}
		}
		m := g.table(depth, in)
		return term[bool]{func(in []Value) Value {
			return implies(prim("has", m.v(in), k.v(in), vInt), c.v(append(in[:len(in):len(in)], prim("get", m.v(in), k.v(in), vInt))))
		}, func(in []int64) bool {
			v, ok := m.x(in)[k.x(in)]
			return !ok || c.x(append(in[:len(in):len(in)], v))
		}}
	}
	c := g.cond(less, in+2)
	body := func(in []Value) Value {
		return VLam{"i", func(i Value) Value {
			return VLam{"v", func(v Value) Value { return c.v(append(in[:len(in):len(in)], i, v)) }}
		}}
	}
	if g.IntN(2) == 0 {
		xs := g.list(depth, in)
		return term[bool]{func(in []Value) Value { return prim("every", xs.v(in), body(in), vInt, VLit{false}) }, func(in []int64) bool {
			all := true
			for i, v := range xs.x(in) {
				all = all && c.x(append(in[:len(in):len(in)], int64(i), v))
			}
			return all
		}}
	}
	m := g.table(depth, in)
	return term[bool]{func(in []Value) Value { return prim("every", m.v(in), body(in), vInt, VLit{true}) }, func(in []int64) bool {
		all := true
		for i, v := range m.x(in) {
			all = all && c.x(append(in[:len(in):len(in)], i, v))
		}
		return all
	}}
}

// TestZ3 has what the prover that gocube had before Z3 couldn't do.
func TestZ3(t *testing.T) {
	src, err := os.ReadFile("examples/search.cube")
	if err != nil {
		t.Fatal(err)
	}
	const half = "low + (high-low)/2"
	broken := strings.Replace(string(src), half, "(low + high) / 2", 1)
	for name, c := range map[string]struct{ src, want string }{
		"binary search":     {string(src), ""},
		"the famous one":    {broken, "can't prove that this index isn't negative"},
		"it never ends":     {strings.Replace(string(src), "low = mid + 1", "low = mid", 1), "can't prove"},
		"equal arguments":   {`package p; trusted type T; trusted pure func room(t *T) int; checked func F(a, b *T) requires a == b && room(a) > 3 ensures room(b) > 3 { }`, ""},
		"other arguments":   {`package p; trusted type T; trusted pure func room(t *T) int; checked func F(a, b *T) requires room(a) > 3 ensures room(b) > 3 { }`, "can't prove"},
		"below the largest": {`package p; pure func F(n int64) int64 requires 0 <= n && n < 9223372036854775807 ensures 0 < result { return n + 1 }`, ""},
		"the largest":       {`package p; pure func F(n int64) int64 requires 0 <= n ensures 0 < result { return n + 1 }`, "can't prove"},
		"one key":           {`package p; checked func F(m map[string]int, j, k string) { _, a := m[j]; _, b := m[k]; if a && b && len(m) == 1 { assert j == k } }`, ""},
		"two keys":          {`package p; checked func F(m map[string]int, j, k string) { _, a := m[j]; _, b := m[k]; if a && b && len(m) == 2 { assert j == k } }`, "can't prove"},
		"last digit":        {`package p; pure func F(n int) int requires n >= 0 ensures 0 <= result && result < 10 && 10*(n/10) + result == n { return n % 10 }`, ""},
	} {
		_, _, err := process("t.cube", []byte(c.src))
		if c.want == "" && err != nil || c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// TestNoZ3 makes sure that nothing is accepted if Z3 doesn't answer.
func TestNoZ3(t *testing.T) {
	src := []byte("package p; pure func F(n int) int requires n > 3 ensures result > 2 { return n }")
	old := z3.in
	z3.in = nil // the one that runs stays as it is
	oldOut := z3.out
	defer func() { z3.in, z3.out = old, oldOut }()
	for _, name := range []string{"no-such-program", "true", "echo"} {
		t.Setenv("GOCUBE_Z3", name)
		if _, _, err := process("t.cube", src); err == nil || !strings.Contains(err.Error(), "Install it with") {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// TestQuestions says true things only, about numbers, slices, maps, strings and floats. If Z3
// finds a contradiction, then what smt.go says about them is wrong. To see that it says enough, it also gets
// one false thing about numbers each time.
func TestQuestions(t *testing.T) {
	first := uint64(0) // to try others
	if s, err := strconv.ParseUint(os.Getenv("GOCUBE_SEED"), 10, 64); err == nil {
		first = s
	}
	was := wide
	defer func() { wide = was }()
	found, tried := 0, 0
	names := make([]string, 50)
	for i := range names {
		names[i] = fmt.Sprintf("%c%d", "nxmsf"[min(i/10, 4)], i%10)
	}
	for seed := range uint64(1000) {
		seed += first
		g := newGuess(rand.New(rand.NewPCG(seed, 7)), []uint{32, 64}[seed%2])
		wide = g.bits == 64
		var facts []Fact
		for range 1 + g.IntN(6) {
			c := g.cond(g.IntN(4), 0)
			facts = append(facts, Fact{c.v(nil), c.x(nil)})
		}
		if contradict(50, facts, g.bits) {
			for _, f := range facts {
				t.Logf("%v: %s", f.Is, show(names, f.V))
			}
			t.Fatalf("seed %d: refuted what is true for ints %v, lists %v, maps %v, strings %q, floats %v", seed, g.ints, g.lists, g.tables, g.texts, g.floats)
		}
		if seed%4 > 1 {
			continue
		}
		for i, n := range g.ints { // now it's known what the numbers are
			if n > 1<<30 || n < -1<<30 {
				facts = nil
				break
			}
			facts = append(facts, Fact{prim("==", VVar{i, "x"}, VLit{n}), true})
		}
		if facts == nil {
			continue
		}
		g.exact = true
		c := op("<=", g.number(2, 0), g.number(2, 0), func(x, y int64) bool { return x <= y })
		tried++
		if contradict(50, append(facts, Fact{c.v(nil), !c.x(nil)}), g.bits) {
			found++
		} else if tried-found < 40 {
			t.Logf("missed: %s, for ints %v, lists %v, maps %v", show(names, c.v(nil)), g.ints, g.lists, g.tables)
		}
	}
	t.Logf("found %d of %d", found, tried)
	if found < tried {
		t.Errorf("found only %d of %d", found, tried)
	}
}
