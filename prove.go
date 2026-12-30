package main

// prove.go: decides whether a condition follows from what is known. Z3 does the work, see smt.go
// for how it's asked. The checker trusts the answer: there is no proof term. That makes Z3 and
// the way it's asked part of what you have to believe.

import (
	"fmt"
	"go/token"
	"maps"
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
	facts := append([]Fact(nil), c.Facts...)
	here := c.isFromHere(goal) // and not about what failed on a way that ended
	for _, f := range *c.Learned {
		if !here || c.isFromHere(f.V) {
			facts = append(facts, f)
		}
	}
	return c.follows(facts, goal)
}

// resultOf starts the name of what a call gives, until a variable has it.
const resultOf = "result of "

// isFromHere reports whether v can be about the variables that are known here. What was learned on
// another way through the func is true too, but it's of no use, and it takes time.
func (c Ctx) isFromHere(v Value) bool {
	switch v := v.(type) {
	case VVar:
		if v.Level >= c.level() {
			return v.Level >= 1<<29 // one that stands for any other
		}
		now, ok := c.Env[v.Level].(VVar)
		// What a call gives may have got the name of a variable since.
		return !ok || now.Level != v.Level || now.Name == v.Name || strings.HasPrefix(v.Name, resultOf)
	case VPrim:
		return !slices.ContainsFunc(v.Args, func(a Value) bool { return !c.isFromHere(a) })
	case VCon:
		return !slices.ContainsFunc(v.Args, func(a Value) bool { return !c.isFromHere(a) })
	case VIf:
		return c.isFromHere(v.Cond) && c.isFromHere(v.Then) && c.isFromHere(v.Else)
	case VElim:
		return c.isFromHere(v.X)
	case VApp:
		return c.isFromHere(v.Fn) && c.isFromHere(v.Arg)
	case VLam:
		return c.isFromHere(v.Body(VVar{1 << 30, v.Name}))
	case VLoop:
		return !slices.ContainsFunc(v.Args, func(a Value) bool { return !c.isFromHere(a) }) && c.isFromHere(v.Step)
	}
	return true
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

// follows does the work for proves. To prove a goal, it says that the goal is false, and asks Z3
// whether that contradicts the facts.
func (c Ctx) follows(facts []Fact, goal Value) bool {
	todo := append(facts[:len(facts):len(facts)], Fact{goal, false})
	// int has 32 or 64 bits depending on the machine: it must hold on both.
	no, wraps := contradictory(c.level(), todo, 64)
	return no && (wide || !wraps || contradict(c.level(), todo, 32))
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

// promise is what a call with these arguments ensures, if they meet what it requires.
func (g *Global) promise(args []Value) Value {
	result := g.Val
	for _, a := range args {
		result = apply(result, a)
	}
	var v Value = VLit{true}
	for _, e := range slices.Backward(g.Ensures) {
		rest := v
		v = choose(eval(append(args[:len(args):len(args)], result), e), func() Value { return rest }, func() Value { return VLit{false} })
	}
	for _, r := range slices.Backward(g.Requires) {
		rest := v
		v = choose(eval(args, r), func() Value { return rest }, func() Value { return VLit{true} })
	}
	return v
}

// someKey is the name of a key that stands for any other. No variable is called that.
const someKey = "some key"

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
		if x, ok := x.(VPrim); !ok || x.Op != u.Op {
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
	case VLoop:
		if noFuncs(x) {
			return occursInside(level, x, v)
		}
		return false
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
	case VLoop:
		if noFuncs(x) {
			return instead(level, v, x, y)
		}
	}
	return v
}

// A loop that nobody can finish here is a value too, such as slices.Contains(xs, x) written as a
// pure func. Then an equation about xs or x also counts inside. There, x has to be plain: with
// no funcs in it, there's no mixing up its variables with those of the loop.

func noFuncs(x Value) bool {
	switch x := x.(type) {
	case VVar, VLit:
		return true
	case VElim:
		return x.D.Struct && noFuncs(x.X)
	case VPrim:
		return !slices.ContainsFunc(x.Args, func(a Value) bool { return !noFuncs(a) })
	case VCon:
		return !slices.ContainsFunc(x.Args, func(a Value) bool { return !noFuncs(a) })
	}
	return false
}

// occursInside is occurs, also inside of funcs.
func occursInside(level int, x, v Value) bool {
	any := func(vs ...Value) bool {
		return slices.ContainsFunc(vs, func(v Value) bool { return occursInside(level, x, v) })
	}
	if reflect.TypeOf(x) == reflect.TypeOf(v) && equal(level, x, v) {
		return true
	}
	switch v := v.(type) {
	case VPrim:
		return any(v.Args...)
	case VIf:
		return any(v.Cond, v.Then, v.Else)
	case VCon:
		return any(v.Args...)
	case VElim:
		return v.D.Struct && any(v.X)
	case VApp:
		return any(v.Fn, v.Arg)
	case VLam:
		return any(v.Body(VVar{1 << 30, v.Name}))
	case VLoop:
		return any(v.Args...) || any(v.Step)
	}
	return false
}

// instead is exchange, also inside of funcs.
func instead(level int, v, x, y Value) Value {
	in := func(v Value) Value { return instead(level, v, x, y) }
	each := func(vs []Value) []Value {
		out := make([]Value, len(vs))
		for i, v := range vs {
			out[i] = in(v)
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
		return choose(in(v.Cond), func() Value { return in(v.Then) }, func() Value { return in(v.Else) })
	case VCon:
		v.Args = each(v.Args)
		return v
	case VElim:
		if !v.D.Struct {
			return v
		}
		return elim(v, in(v.X))
	case VApp:
		return apply(in(v.Fn), in(v.Arg))
	case VLam:
		return VLam{v.Name, func(a Value) Value { return in(v.Body(a)) }}
	case VLoop:
		var out Value = VLoop{N: v.N, Cond: in(v.Cond), Step: in(v.Step), G: v.G, Of: each(v.Of)}
		for _, a := range v.Args {
			out = apply(out, in(a))
		}
		return out
	}
	return v
}
