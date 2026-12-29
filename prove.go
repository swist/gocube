package main

// prove.go: decides whether a condition follows from what is known. It is the
// counterpart of Lean's omega, but much smaller. The checker trusts its answer:
// it doesn't produce a proof term. That makes this file part of what you have
// to believe.
//
// The method is refutation. To prove a goal, assume it is false and look for a
// contradiction in every case.

import (
	"fmt"
	"go/token"
	"maps"
	"math/big"
	"reflect"
	"slices"
	"strconv"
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
	facts := c.Facts[min(len(c.Axioms), len(c.Facts)):]
	about := facts
	if len(facts) > 12 { // too much to read, so only show what could matter
		for _, near := range c.relevant(facts, goal) {
			if about = near; len(near) > 0 {
				break
			}
		}
	}
	for _, f := range about {
		v := f.V
		if !f.Is {
			v = negate(v)
		}
		if s := c.show(v); s != "true" && !slices.Contains(known, s) {
			known = append(known, s)
		}
	}
	if known == nil {
		known = []string{"nothing"}
	}
	if n := len(facts) - len(about); n > 0 {
		known = append(known, fmt.Sprintf("and %s about other things", plural(n, "fact")))
	}
	need := c.show(goal)
	fail(pos, "can't prove %s\n    need  %s\n    know  %s%s", what, need, strings.Join(known, "\n          "), countHint(need)+endHint(need))
}

func (c Ctx) proves(goal Value) bool {
	if l, ok := goal.(VLit); ok && l.V == true {
		return true
	}
	// The same question comes up often, because every look at p.X has to find p.
	k := asked{n: len(c.Facts), learned: c.Learned, m: len(*c.Learned), level: c.level()}
	if k.n > 0 {
		k.last = &c.Facts[k.n-1]
	}
	for _, a := range c.Answers[k] {
		if equal(c.level(), a.V, goal) {
			return a.Is
		}
	}
	yes := c.work(goal)
	c.Answers[k] = append(c.Answers[k], Fact{goal, yes})
	return yes
}

// asked says what was known when something had to be proved. Facts are never changed,
// only added, so the place of the last one says which they are.
type asked struct {
	last    *Fact
	learned *[]Fact
	n, m    int
	level   int
}

func (c Ctx) work(goal Value) bool {
	facts := append(append([]Fact(nil), c.Facts...), *c.Learned...)
	// Most of what is known has nothing to do with the goal. So first try only what
	// is about the same unknowns, and then what is about the unknowns in that.
	if len(facts) > 8 {
		for _, some := range c.relevant(facts, goal) {
			if len(some) < len(facts) && c.follows(some, goal) {
				return true
			}
		}
	}
	return c.follows(facts, goal)
}

// relevant lists the facts that share an unknown with the goal, then also those
// that share one with these, and so on.
func (c Ctx) relevant(facts []Fact, goal Value) (out [][]Fact) {
	near := map[string]bool{}
	unknownsIn(goal, near)
	used := make([]bool, len(facts))
	for range 3 {
		more := map[string]bool{}
		for i, f := range facts {
			if used[i] {
				continue
			}
			in := map[string]bool{}
			unknownsIn(f.V, in)
			for k := range in {
				if near[k] {
					used[i] = true
					maps.Copy(more, in)
					break
				}
			}
		}
		if len(more) == 0 {
			break
		}
		var some []Fact
		for i, f := range facts {
			if used[i] {
				some = append(some, f)
			}
		}
		out = append(out, some)
		maps.Copy(near, more)
	}
	return out
}

// unknownsIn adds a name to the set for each unknown in v. A field of an unknown
// struct counts as one of its own.
func unknownsIn(v Value, set map[string]bool) {
	switch v := v.(type) {
	case VVar:
		set[strconv.Itoa(v.Level)] = true
	case VPrim:
		if len(v.Args) == 0 && strings.HasPrefix(v.Op, opaque) {
			set[v.Op] = true
		}
		for _, a := range v.Args {
			unknownsIn(a, set)
		}
	case VIf:
		unknownsIn(v.Cond, set)
		unknownsIn(v.Then, set)
		unknownsIn(v.Else, set)
	case VCon:
		for _, a := range v.Args {
			unknownsIn(a, set)
		}
	case VApp:
		unknownsIn(v.Fn, set)
		unknownsIn(v.Arg, set)
	case VLam:
		unknownsIn(v.Body(VVar{1 << 30, "x"}), set)
	case VElim:
		path := ""
		var x Value = v
		for {
			e, ok := x.(VElim)
			if !ok || e.Field == 0 {
				break
			}
			path, x = "."+strconv.Itoa(e.Field)+path, e.X
		}
		if root, ok := x.(VVar); ok {
			set[strconv.Itoa(root.Level)+path] = true
			return
		}
		unknownsIn(v.X, set)
	}
}

// follows does the work for proves.
func (c Ctx) follows(facts []Fact, goal Value) bool {
	todo := append(facts[:len(facts):len(facts)], Fact{goal, false})
	// int has 32 or 64 bits depending on the machine: it must hold on both.
	for _, bits := range []uint{32, 64} {
		if wide && bits == 32 {
			continue
		}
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
	old := len(atoms) // these don't contradict each other, as was found before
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
	var keys []asKey
	var everies []VPrim
	for _, f := range atoms {
		keys = keysIn(level, f.V, keys)
		if p, ok := f.V.(VPrim); ok && (p.Op == "every" || p.Op == "alike") && f.Is {
			everies = append(everies, p)
		}
	}
	// use says what every, or two equal maps, say about a key.
	use := func(e VPrim, k asKey) {
		switch {
		case !equal(level, e.Args[2], k.ty):
		case e.Op == "alike":
			todo = append(todo, Fact{agree(e, k.k), true})
		default:
			todo = append(todo, Fact{instance(e, k.k), true})
		}
	}
	add := func(f Fact) {
		atoms = append(atoms, f)
		if p, ok := f.V.(VPrim); ok && p.Op == "every" {
			if f.Is {
				for _, k := range keys {
					use(p, k)
				}
				everies = append(everies, p)
			} else { // it's wrong for some key
				k := VVar{level, someKey}
				level++
				todo = append(todo, Fact{instance(p, k), false})
			}
		}
		if p, ok := f.V.(VPrim); ok && p.Op == "alike" {
			if f.Is {
				for _, k := range keys {
					use(p, k)
				}
				everies = append(everies, p)
				todo = append(todo, Fact{prim("same", p.Args[0], p.Args[1]), true})
			} else { // they differ at some key
				k := VVar{level, someKey}
				level++
				todo = append(todo, Fact{agree(p, k), false})
			}
		}
		if p, ok := f.V.(VPrim); ok && p.Op == "same" && len(p.Args) == 3 && !f.Is { // so are slices
			k := VVar{level, someKey}
			level++
			todo = append(todo, Fact{differ(p, k), true})
		}
		if n := len(keys); n < 40 {
			keys = keysIn(level, f.V, keys)
			for _, k := range keys[n:] {
				for _, e := range everies {
					use(e, k)
				}
			}
		}
		if p, ok := f.V.(VPrim); ok && f.Is && p.Op == "has" { // so it isn't empty
			todo = append(todo, Fact{prim("made", p.Args[0]), true}, Fact{prim("<", VLit{int64(0)}, prim("len", p.Args[0])), true})
		}
		if p, ok := f.V.(VPrim); ok && !f.Is && p.Op == "made" {
			todo = append(todo, Fact{prim("==", prim("len", p.Args[0]), VLit{int64(0)}), true})
		}
		if p, ok := f.V.(VPrim); ok && f.Is && (p.Op == "same" || p.Op == "==") { // equal slices have equal lengths
			for k, x := range p.Args[:2] {
				if !stuck(x) || occurs(level, x, p.Args[1-k]) {
					continue
				}
				found := func(v Value) bool { return occurs(level, x, v) }
				if p.Op == "==" { // for ints, that is only worth it if they are keys
					found = func(v Value) bool { return isKeyIn(level, x, v) }
				}
				// Everywhere else, one takes the place of the other.
				swap := func(fs []Fact) (same, changed []Fact) {
					for _, f := range fs {
						if found(f.V) {
							changed = append(changed, Fact{exchange(level, f.V, x, p.Args[1-k]), f.Is})
						} else {
							same = append(same, f)
						}
					}
					return same, changed
				}
				var a, b, c []Fact
				before, _ := swap(atoms[:old])
				old = len(before)
				atoms, a = swap(atoms[:len(atoms)-1])
				todo, b = swap(todo)
				split, c = swap(split)
				changed := append(append(a, b...), c...)
				// An equation found earlier may be about what these say now.
				n, end, again := 0, old, []Fact(nil)
				for i, e := range atoms {
					if gone := tookPlace(level, e); gone != nil && slices.ContainsFunc(changed, func(f Fact) bool { return occurs(level, gone, f.V) }) {
						again = append(again, e)
						if i < end {
							old--
						}
						continue
					}
					atoms[n] = e
					n++
				}
				atoms = atoms[:n]
				todo = append(append(todo, changed...), again...)
				atoms = append(atoms, f)
				break
			}
			for k, x := range p.Args[:2] {
				if b, ok := x.(VPrim); ok && isTable(b) {
					n := prim("len", b)
					todo = append(todo, Fact{prim("<=", VLit{int64(0)}, n), true}, Fact{prim("==", prim("len", p.Args[1-k]), n), true},
						Fact{sameKey(vBool, prim("made", p.Args[1-k]), prim("made", b)), true})
				}
				if b, ok := x.(VPrim); ok && b.Op == "build" {
					n := prim("len", b)
					todo = append(todo, Fact{prim("<=", VLit{int64(0)}, n), true}, Fact{prim("==", prim("len", p.Args[1-k]), n), true})
				}
			}
		}
		n := len(known)
		if n < 100 {
			known = structsIn(level, f.V, known)
		}
		k := len(minus)
		if k < 20 {
			minus = differencesIn(level, f.V, minus)
		}
		for _, v := range minus[k:] {
			todo = append(todo, Fact{rule(v.(VPrim), bits), true})
		}
		for _, e := range known[n:] {
			for _, r := range e.D.requires(e.Params, e.X) {
				todo = append(todo, Fact{r, true})
			}
			for i := range e.D.Names {
				if r := inRange(eval(e.Params, e.D.Cons[0].Fields[i]), structField(e.D, e.Params, i, e.X)); r != nil {
					todo = append(todo, Fact{r, true})
				}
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
			if v.Op == "u<" || v.Op == "u<=" {
				todo = append(todo, Fact{unsigned(v), f.Is})
				continue
			}
			if v.Op == "==" && f.Is && equal(level, v.Args[0], v.Args[1]) {
				continue // that says nothing
			}
			if v.Op == "==" {
				if e, shorter := cancel(level, v); shorter {
					todo = append(todo, Fact{e, f.Is})
					continue
				}
			}
			if s := scaled(v, bits); s != nil && !slices.ContainsFunc(atoms, func(a Fact) bool { return equal(level, a.V, v) }) {
				todo = append(todo, Fact{s, true})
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
	if conflict(level, atoms, old, bits) {
		return true
	}
	if len(split) == 0 {
		return linearConflict(level, atoms, bits) || pinned(level, atoms, keys, bits, cases)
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

// someKey is the name of a key that stands for any other. No variable is called that.
const someKey = "some key"

// pinned looks for an index that stands for any other, but that can only be one of those
// that came up. Then what is known about that one goes for it too.
func pinned(level int, atoms []Fact, keys []asKey, bits uint, cases *int) bool {
	for _, k := range keys {
		if x, ok := k.k.(VVar); !ok || x.Name != someKey || !equal(level, k.ty, vInt) {
			continue
		}
		for _, j := range keys {
			if equal(level, k.k, j.k) || !equal(level, j.ty, vInt) {
				continue
			}
			never := func(x, y Value) bool {
				with := append(atoms[:len(atoms):len(atoms)], Fact{prim("<", x, y), true})
				return conflict(level, with, len(atoms), bits) || linearConflict(level, with, bits)
			}
			if same := prim("==", k.k, j.k); never(k.k, j.k) && never(j.k, k.k) &&
				!slices.ContainsFunc(atoms, func(f Fact) bool { return f.Is && equal(level, f.V, same) }) {
				return refute(level, []Fact{{same, true}}, atoms, bits, cases)
			}
		}
	}
	return false
}

// tookPlace is what an equation has taken the place of in the other facts.
func tookPlace(level int, f Fact) Value {
	if p, ok := f.V.(VPrim); ok && f.Is && p.Op == "same" {
		for k, x := range p.Args[:2] {
			if stuck(x) && !occurs(level, x, p.Args[1-k]) {
				return x
			}
		}
	}
	return nil
}

// stuck reports whether v is an unknown, or a part of one.
func stuck(v Value) bool {
	switch v := v.(type) {
	case VVar:
		return true
	case VElim:
		return v.D.Struct
	case VPrim:
		return v.Op == "at" || v.Op == "get" || v.Op == "kind" || v.Op == "unboxed"
	}
	return false
}

// isKeyIn reports whether x is a key that v looks up somewhere, or an index.
func isKeyIn(level int, x, v Value) bool {
	if v, ok := v.(VIf); ok {
		return isKeyIn(level, x, v.Cond) || isKeyIn(level, x, v.Then) || isKeyIn(level, x, v.Else)
	}
	return slices.ContainsFunc(keysIn(level, v, nil), func(k asKey) bool { return occurs(level, x, k.k) })
}

// occurs reports whether x is somewhere in v. Like exchange, it doesn't look into
// everything, which only means that less can be proved.
func occurs(level int, x, v Value) bool {
	switch u := v.(type) {
	case VPrim:
		for _, a := range u.Args {
			if occurs(level, x, a) {
				return true
			}
		}
		if u.Op != "at" && u.Op != "get" {
			return false
		}
	case VIf:
		return occurs(level, x, u.Cond) || occurs(level, x, u.Then) || occurs(level, x, u.Else)
	case VCon:
		for _, a := range u.Args {
			if occurs(level, x, a) {
				return true
			}
		}
		return false
	case VElim:
		if !u.D.Struct {
			return false
		}
		if occurs(level, x, u.X) {
			return true
		}
	case VVar:
	default:
		return false
	}
	return reflect.TypeOf(x) == reflect.TypeOf(v) && equal(level, x, v)
}

// exchange puts y in the place of x in v.
func exchange(level int, v, x, y Value) Value {
	if !occurs(level, x, v) {
		return v
	}
	each := func(vs []Value) []Value {
		out := make([]Value, len(vs))
		for i, v := range vs {
			out[i] = exchange(level, v, x, y)
		}
		return out
	}
	if reflect.TypeOf(x) == reflect.TypeOf(v) && equal(level, x, v) {
		return y
	}
	switch v := v.(type) {
	case VPrim:
		return prim(v.Op, each(v.Args)...)
	case VIf:
		return choose(exchange(level, v.Cond, x, y),
			func() Value { return exchange(level, v.Then, x, y) }, func() Value { return exchange(level, v.Else, x, y) })
	case VCon:
		v.Args = each(v.Args)
		return v
	case VElim:
		return elim(v, exchange(level, v.X, x, y))
	}
	return v
}

// differencesIn adds the terms in v that have a rule to known, such as x - y. If y is a
// constant, that is a sum.
func differencesIn(level int, v Value, known []Value) []Value {
	p, ok := v.(VPrim)
	if !ok {
		return known
	}
	for _, a := range p.Args {
		known = differencesIn(level, a, known)
	}
	if !hasRule(p.Op) || slices.ContainsFunc(known, func(k Value) bool { return equal(level, k, v) }) {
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
				total = VPrim{Op: "+", Args: []Value{total, v}}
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

// conflict looks for a contradiction among the atoms. There is none among the first
// old ones.
func conflict(level int, atoms []Fact, old int, bits uint) bool {
	compares, aliases := false, false
	for i, f := range atoms[old:] {
		if p, ok := f.V.(VPrim); ok && (p.Op == "<" || p.Op == "<=" || p.Op == "==") {
			compares = true
			continue
		} else if ok && p.Op == "same" {
			aliases = true
		}
		for _, g := range atoms[:old+i] {
			if f.Is != g.Is && equal(level, f.V, g.V) {
				return true
			}
		}
	}
	return aliases && aliasConflict(level, atoms) || floatConflict(level, atoms) || compares && compareConflict(level, atoms, bits)
}

// compareConflict looks at the comparisons among the atoms.
func compareConflict(level int, atoms []Fact, bits uint) bool {
	one := big.NewInt(1)
	half := new(big.Int).Lsh(one, bits-1)
	a := &arith{level: level, lo: new(big.Int).Neg(half), hi: new(big.Int).Sub(half, one)}
	for _, f := range atoms {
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
		}
	}
	// With too many cases it gives up, which is always safe.
	return len(a.sums) <= 16 && a.impossible(a.bounds, a.sums, new(big.Int).Lsh(one, bits))
}

// aliasConflict looks for pointers that are different, and yet the same according
// to the other atoms.
func aliasConflict(level int, atoms []Fact) bool {
	var groups [][]Value // each has values that are the same
	find := func(v Value) int {
		for i, g := range groups {
			for _, w := range g {
				if equal(level, v, w) {
					return i
				}
			}
		}
		return -1
	}
	each := func(is bool, f func(x, y Value)) {
		for _, a := range atoms {
			if p, ok := a.V.(VPrim); ok && p.Op == "same" && a.Is == is {
				f(p.Args[0], p.Args[1])
			}
		}
	}
	each(true, func(x, y Value) {
		var place [2]int
		for k, v := range []Value{x, y} {
			if place[k] = find(v); place[k] < 0 {
				groups = append(groups, []Value{v})
				place[k] = len(groups) - 1
			}
		}
		if i, j := place[0], place[1]; i != j {
			groups[i] = append(groups[i], groups[j]...)
			groups[j] = nil
		}
	})
	bad := false
	each(false, func(x, y Value) {
		if bad {
			return
		}
		i := find(x)
		bad = i >= 0 && i == find(y) || i < 0 && equal(level, x, y)
	})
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
		if p.Op != "+" {
			return r, zero
		}
		if l, ok := p.Args[len(p.Args)-1].(VLit); ok {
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

// scaled says what x*k <= c means for x, where k and c are constants, as in
// d*time.Second <= time.Minute. linear.go does this for a small k.
func scaled(p VPrim, bits uint) Value {
	if p.Op != "<" && p.Op != "<=" {
		return nil
	}
	for side := range 2 {
		c, ok1 := p.Args[1-side].(VLit)
		m, ok2 := p.Args[side].(VPrim)
		if !ok1 || !ok2 {
			continue
		}
		x, k, ok := multiple(m)
		if !ok || k < 1<<10 {
			continue
		}
		n, isInt := c.V.(int64)
		if !isInt {
			continue
		}
		down := func(n int64) int64 { // n / k, rounded down
			q := n / k
			if n%k != 0 && n < 0 {
				q--
			}
			return q
		}
		most := (int64(1)<<(bits-1) - 1) / k // then x*k is exact
		var small Value
		switch { // x*k <= n, x*k < n, n <= x*k, n < x*k
		case side == 0 && p.Op == "<=":
			small = prim("<=", x, VLit{down(n)})
		case side == 0:
			small = prim("<", x, VLit{-down(-n)})
		case p.Op == "<=":
			small = prim("<=", VLit{-down(-n)}, x)
		default:
			small = prim("<", VLit{down(n)}, x)
		}
		return implies(both(prim("<=", VLit{-most}, x), prim("<=", x, VLit{most})), sameKey(vBool, p, small))
	}
	return nil
}
