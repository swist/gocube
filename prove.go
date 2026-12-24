package main

// prove.go: decides whether a condition follows from what is known. It is the
// counterpart of Lean's omega, but much smaller. The checker trusts its answer:
// it doesn't produce a proof term. That makes this file part of what you have
// to believe.
//
// The method is refutation. To prove a goal, assume it is false and look for a
// contradiction in every case.

import (
	"go/token"
	"math/big"
	"slices"
	"strings"
)

// Fact says that the condition V is Is (true or false).
type Fact struct {
	V  Value
	Is bool
}

func negate(v Value) Value {
	return choose(v, func() Value { return VLit{false} }, func() Value { return VLit{true} })
}

func (c Ctx) assume(v Value, is bool) Ctx {
	n := len(c.Facts)
	c.Facts = append(c.Facts[:n:n], Fact{v, is})
	return c
}

func (c Ctx) mustProve(pos token.Pos, what string, goal Value) {
	if c.proves(goal) {
		return
	}
	var known []string
	for _, f := range c.Facts {
		v := f.V
		if !f.Is {
			v = negate(v)
		}
		if s := c.show(v); !slices.Contains(known, s) {
			known = append(known, s)
		}
	}
	if known == nil {
		known = []string{"nothing"}
	}
	fail(pos, "can't prove %s\n    need  %s\n    know  %s", what, c.show(goal), strings.Join(known, "\n          "))
}

func (c Ctx) proves(goal Value) bool {
	todo := append(append([]Fact(nil), c.Facts...), *c.Learned...)
	todo = append(todo, Fact{goal, false})
	// int has 32 or 64 bits depending on the machine: it must hold on both.
	for _, bits := range []uint{32, 64} {
		cases := 5000
		if !refute(c.level(), todo, nil, bits, &cases) {
			return false
		}
	}
	return true
}

// learn records what a call ensures: if the requires hold, the ensures do too.
// It is true whatever the variables are, so it's safe to keep for later.
func (c Ctx) learn(g *Global, args Env, result Value) {
	var v Value = VLit{true}
	env := append(args, result)
	for i := len(g.Ensures) - 1; i >= 0; i-- {
		rest := v
		v = choose(eval(env, g.Ensures[i]), func() Value { return rest }, func() Value { return VLit{false} })
	}
	for i := len(g.Requires) - 1; i >= 0; i-- {
		rest := v
		v = choose(eval(args, g.Requires[i]), func() Value { return rest }, func() Value { return VLit{true} })
	}
	for _, f := range *c.Learned {
		if equal(c.level(), f.V, v) {
			return
		}
	}
	*c.Learned = append(*c.Learned, Fact{v, true})
}

// refute reports whether the facts contradict each other. It takes them apart
// until only comparisons and unknown bools (the atoms) are left. Facts that need
// two cases wait until the others have had a chance to settle the matter. After
// too many cases it gives up, which is always safe.
func refute(level int, todo, atoms []Fact, bits uint, cases *int) bool {
	if *cases--; *cases < 0 {
		return false
	}
	todo = append([]Fact(nil), todo...)
	atoms = atoms[:len(atoms):len(atoms)]
	var split []Fact
	// A struct that an atom mentions meets what its type requires. Only atoms
	// count: under a condition that is false, xs[i] may not be there at all.
	var known []VElim
	for _, f := range atoms {
		known = structsIn(level, f.V, known)
	}
	var minus []Value
	for _, f := range atoms {
		minus = differencesIn(level, f.V, minus)
	}
	add := func(f Fact) {
		atoms = append(atoms, f)
		n := len(known)
		if n < 100 {
			known = structsIn(level, f.V, known)
		}
		k := len(minus)
		if k < 20 {
			minus = differencesIn(level, f.V, minus)
		}
		for _, v := range minus[k:] {
			todo = append(todo, Fact{differenceRule(v), true})
		}
		for _, e := range known[n:] {
			for _, r := range e.D.requires(e.Params, e.X) {
				todo = append(todo, Fact{r, true})
			}
		}
	}
	for len(todo) > 0 {
		f := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		switch v := f.V.(type) {
		case VLit:
			if v.V.(bool) != f.Is {
				return true
			}
		case VIf:
			t, tok := v.Then.(VLit)
			e, eok := v.Else.(VLit)
			switch {
			case tok && t.V.(bool) != f.Is: // so Cond must be false
				todo = append(todo, Fact{v.Cond, false}, Fact{v.Else, f.Is})
			case eok && e.V.(bool) != f.Is: // so Cond must be true
				todo = append(todo, Fact{v.Cond, true}, Fact{v.Then, f.Is})
			default:
				split = append(split, f)
			}
		case VPrim:
			if v.Op == "==" {
				if e, shorter := cancel(level, v); shorter {
					todo = append(todo, Fact{e, f.Is})
					continue
				}
			}
			if v.Op == "==" && !f.Is {
				split = append(split, f)
			} else {
				add(f)
			}
		default:
			add(f)
		}
	}
	if conflict(level, atoms, bits) {
		return true
	}
	if len(split) == 0 {
		return false
	}
	var one, two []Fact
	switch f := split[0]; v := f.V.(type) {
	case VIf:
		one = []Fact{{v.Cond, true}, {v.Then, f.Is}}
		two = []Fact{{v.Cond, false}, {v.Else, f.Is}}
	case VPrim: // different means below or above
		x, y := v.Args[0], v.Args[1]
		one = []Fact{{prim("<", x, y), true}}
		two = []Fact{{prim("<", y, x), true}}
	}
	return refute(level, append(one, split[1:]...), atoms, bits, cases) &&
		refute(level, append(two, split[1:]...), atoms, bits, cases)
}

// differencesIn adds the terms x - y in v to known, except where y is a constant.
func differencesIn(level int, v Value, known []Value) []Value {
	p, ok := v.(VPrim)
	if !ok {
		return known
	}
	for _, a := range p.Args {
		known = differencesIn(level, a, known)
	}
	if p.Op != "-" || slices.ContainsFunc(known, func(k Value) bool { return equal(level, k, v) }) {
		return known
	}
	return append(known, v)
}

// differenceRule says that if 0 <= y and y <= x, then 0 <= x - y and x - y <= x.
// Nothing can wrap around then.
func differenceRule(v Value) Value {
	x, y := v.(VPrim).Args[0], v.(VPrim).Args[1]
	zero, no := VLit{int64(0)}, func() Value { return VLit{false} }
	both := func(a, b Value) Value { return choose(a, func() Value { return b }, no) }
	return choose(both(prim("<=", zero, y), prim("<=", y, x)),
		func() Value { return both(prim("<=", zero, v), prim("<=", v, x)) },
		func() Value { return VLit{true} })
}

// cancel turns x + y == x + z into y == z. That is right even if both sums wrap.
func cancel(level int, eq VPrim) (Value, bool) {
	var addends func(v Value) []Value
	addends = func(v Value) []Value {
		if p, ok := v.(VPrim); ok && p.Op == "+" {
			return append(addends(p.Args[0]), addends(p.Args[1])...)
		}
		return []Value{v}
	}
	xs, ys := addends(eq.Args[0]), addends(eq.Args[1])
	if len(xs) == 1 && len(ys) == 1 {
		return eq, false
	}
	before := len(xs)
	for i := 0; i < len(xs); i++ {
		for j, y := range ys {
			if equal(level, xs[i], y) {
				xs, ys = slices.Delete(xs, i, i+1), slices.Delete(ys, j, j+1)
				i--
				break
			}
		}
	}
	if len(xs) == before {
		return eq, false
	}
	constant := func(v Value) bool { _, ok := v.(VLit); return ok }
	if !slices.ContainsFunc(append(slices.Clone(xs), ys...), func(v Value) bool { return !constant(v) }) {
		return eq, false // only constants differ, and that needs to know the size of an int
	}
	sum := func(vs []Value) (total Value) {
		slices.SortStableFunc(vs, func(a, b Value) int { // constants last
			switch {
			case constant(b) && !constant(a):
				return -1
			case constant(a) && !constant(b):
				return 1
			}
			return 0
		})
		for _, v := range vs {
			if total == nil {
				total = v
			} else {
				total = VPrim{"+", []Value{total, v}}
			}
		}
		if total == nil {
			total = VLit{int64(0)}
		}
		return total
	}
	return prim("==", sum(xs), sum(ys)), true
}

// A bound says: x - y <= c, where x and y number the unknown ints. Unknown 0
// is the constant zero, so x - 0 <= 5 means x <= 5.
type bound struct {
	x, y int
	c    *big.Int
}

type sum struct { // unknown r is unknown x plus k, wrapping if it overflows
	r, x int
	k    *big.Int
}

type arith struct {
	level  int
	vals   []Value // vals[i] is unknown i+1
	bounds []bound
	sums   []sum
	lo, hi *big.Int
}

func conflict(level int, atoms []Fact, bits uint) bool {
	one := big.NewInt(1)
	half := new(big.Int).Lsh(one, bits-1)
	if aliasConflict(level, atoms) {
		return true
	}
	a := &arith{level: level, lo: new(big.Int).Neg(half), hi: new(big.Int).Sub(half, one)}
	for i, f := range atoms {
		if p, ok := f.V.(VPrim); ok && (p.Op == "<" || p.Op == "<=" || p.Op == "==") {
			x, y := p.Args[0], p.Args[1]
			switch {
			case p.Op == "==":
				a.leq(x, y, 0)
				a.leq(y, x, 0)
			case p.Op == "<" && f.Is:
				a.leq(x, y, -1)
			case p.Op == "<=" && f.Is:
				a.leq(x, y, 0)
			case p.Op == "<": // not x < y
				a.leq(y, x, 0)
			default: // not x <= y
				a.leq(y, x, -1)
			}
			continue
		}
		for _, g := range atoms[:i] {
			if f.Is != g.Is && equal(level, f.V, g.V) {
				return true
			}
		}
	}
	if len(a.sums) > 16 {
		return false // too many cases: give up, which is always safe
	}
	return a.impossible(a.bounds, a.sums, new(big.Int).Lsh(one, bits))
}

// aliasConflict looks for pointers that are different, and yet the same according
// to the other atoms.
func aliasConflict(level int, atoms []Fact) bool {
	var groups [][]Value
	find := func(v Value) int {
		for i, g := range groups {
			for _, w := range g {
				if equal(level, v, w) {
					return i
				}
			}
		}
		groups = append(groups, []Value{v})
		return len(groups) - 1
	}
	each := func(is bool, f func(x, y Value)) {
		for _, a := range atoms {
			if p, ok := a.V.(VPrim); ok && p.Op == "same" && a.Is == is {
				f(p.Args[0], p.Args[1])
			}
		}
	}
	each(true, func(x, y Value) {
		if i, j := find(x), find(y); i != j {
			groups[i] = append(groups[i], groups[j]...)
			groups[j] = nil
		}
	})
	bad := false
	each(false, func(x, y Value) { bad = bad || find(x) == find(y) })
	return bad
}

// leq records x <= y + c.
func (a *arith) leq(x, y Value, c int64) {
	xi, xk := a.unknown(x)
	yi, yk := a.unknown(y)
	k := new(big.Int).Sub(yk, xk)
	a.bounds = append(a.bounds, bound{xi, yi, k.Add(k, big.NewInt(c))})
}

// unknown writes v as an unknown plus a constant.
func (a *arith) unknown(v Value) (int, *big.Int) {
	zero := new(big.Int)
	if l, ok := v.(VLit); ok {
		return 0, big.NewInt(l.V.(int64))
	}
	for i, w := range a.vals {
		if equal(a.level, v, w) {
			return i + 1, zero
		}
	}
	a.vals = append(a.vals, v)
	r := len(a.vals)
	// Every int is in range, and a length is never negative.
	a.bounds = append(a.bounds, bound{r, 0, a.hi}, bound{0, r, new(big.Int).Neg(a.lo)})
	// A path between ints stands still, because every int is an island.
	if from, to, ok := ends(v); ok {
		for _, end := range []Value{from, to} {
			x, k := a.unknown(end)
			a.bounds = append(a.bounds, bound{r, x, k}, bound{x, r, new(big.Int).Neg(k)})
		}
	}
	if p, ok := v.(VPrim); ok {
		if p.Op == "len" {
			a.bounds = append(a.bounds, bound{0, r, zero})
		}
		if l, ok := p.Args[len(p.Args)-1].(VLit); ok && p.Op == "+" {
			k := big.NewInt(l.V.(int64))
			if _, lit := p.Args[0].(VLit); !lit && k.Cmp(a.lo) >= 0 && k.Cmp(a.hi) <= 0 {
				x, _ := a.unknown(p.Args[0])
				a.sums = append(a.sums, sum{r, x, k})
			}
		}
	}
	return r, zero
}

// impossible reports whether no choice of ints meets the bounds. Each sum has
// two cases: it is exact, or it wrapped around by size.
func (a *arith) impossible(bounds []bound, sums []sum, size *big.Int) bool {
	if cycle(len(a.vals)+1, bounds) {
		return true
	}
	if len(sums) == 0 {
		return false
	}
	s, rest := sums[0], sums[1:]
	wrapped := new(big.Int).Sub(s.k, size)
	if s.k.Sign() < 0 {
		wrapped.Add(s.k, size)
	}
	for _, k := range []*big.Int{s.k, wrapped} {
		with := append(bounds[:len(bounds):len(bounds)], bound{s.r, s.x, k}, bound{s.x, s.r, new(big.Int).Neg(k)})
		if !a.impossible(with, rest, size) {
			return false
		}
	}
	return true
}

// cycle looks for bounds that add up to 0 <= something negative. In a graph
// with an edge per bound that is a negative cycle, which Bellman-Ford finds:
// without one, distances settle within n rounds.
func cycle(n int, bounds []bound) bool {
	dist := make([]*big.Int, n)
	for i := range dist {
		dist[i] = new(big.Int)
	}
	for round := 0; round <= n; round++ {
		changed := false
		for _, b := range bounds {
			if d := new(big.Int).Add(dist[b.y], b.c); d.Cmp(dist[b.x]) < 0 {
				dist[b.x], changed = d, true
			}
		}
		if !changed {
			return false
		}
	}
	return true
}
