package main

// closures.go: funcs as values, in checked code.
//
// A pure func literal is a value like any other. A literal that does more can be one of three
// things:
//
//	elapsed := func() time.Duration { ... }     1. a name for a few lines
//	sort.Slice(xs, func(i, j int) bool {...})   2. something that is called while a call runs
//	return func(x int) int { sum += x ... }     3. something that is kept
//
// 1. If a variable is only ever called, each call is checked as if the body stood there.
//
// 2. A contract says calls(f) if f is only called until the func returns. Then the literal is
// checked as the body of a loop, which runs any number of times just before the call. So it
// may change what is around it. calls(f, x) says that x is true each time. If f has
// parameters, then x is a func with the same ones. And calls(f, owns(p)) says that f may use
// p, although the func got it as well.
//
// 3. Anybody can call what is kept, at any time and next to other goroutines. So it can only use
// what doesn't change, and what has a lock. But it can have variables for itself: sum is one,
// as long as nobody else uses it. Then only one can have the func too, which is what
// owns(result) says.
//
// A pure func gives the same answer each time, and a contract can say what that is. None of
// these does. So nothing is known about what they give, and a func that wants a pure one
// doesn't take them.

import (
	"fmt"
	"go/token"
	"maps"
	"slices"
	"strings"
)

type (
	Results struct { // the results of a func type, unless it's exactly one
		At   token.Pos
		List []Param
	}
	// runLit calls a func literal once, with arguments that nobody knows.
	runLit struct {
		At   token.Pos
		Lit  *FuncLit
		run  *closure
		what []Expr // what goes for them
		in   *Ctx   // where those are said
		used []Expr // the arguments that it may use, although the call has them too
	}
)

func (e *Results) Pos() token.Pos { return e.At }

// closure is a func literal, and where it was.
type closure struct {
	lit     *FuncLit
	scope   *Ctx
	params  []Value
	results []Value
	lits    []*closure // the arguments that are funcs too, for inline
	erased  bool       // it's the body of a trusted func
}

// nullary is the type of a func without parameters.
const nullary = "func()"

func (c Ctx) resultsType(e *Results) (Term, Value) {
	var ts []Term
	for _, p := range e.List {
		t, _ := c.typ(p.Type)
		ts = append(ts, t)
	}
	if len(ts) == 0 {
		return TPrim{Op: noResult.Op}, VUniv{Level: 0}
	}
	return TPrim{Op: "results", Args: ts}, VUniv{Level: 0}
}

// isFunc reports whether ty is a type of funcs, and not one that says something.
func isFunc(ty Value) bool {
	switch t := ty.(type) {
	case VPi:
		switch t.Dom.(type) {
		case VUniv, VInterval:
			return false
		}
		return true
	case VPrim:
		return t.Op == nullary
	}
	return false
}

// neverPure reports whether a func type is one that no pure func has.
func neverPure(ty Value) bool {
	if p, ok := ty.(VPrim); ok {
		return p.Op == nullary
	}
	for {
		pi, ok := ty.(VPi)
		if !ok {
			p, ok := ty.(VPrim)
			return ok && (p.Op == noResult.Op || p.Op == "results")
		}
		ty = pi.Cod(VLit{false})
	}
}

// signature gives the types of the parameters and the results.
func signature(ty Value, n int) (params, outs []Value) {
	if p, ok := ty.(VPrim); ok && p.Op == nullary {
		return nil, results(p.Args[0])
	}
	for range n {
		pi, ok := ty.(VPi)
		if !ok {
			break
		}
		params = append(params, pi.Dom)
		ty = pi.Cod(VLit{false})
	}
	return params, results(ty)
}

func arity(ty Value) int {
	n := 0
	for {
		pi, ok := ty.(VPi)
		if !ok {
			return n
		}
		n, ty = n+1, pi.Cod(VLit{false})
	}
}

// asLit gives e as a func literal, or nil.
func asLit(e Expr) *FuncLit {
	switch e := e.(type) {
	case *FuncLit:
		return e
	case *Routine:
		return &FuncLit{&FuncType{At: e.At, Result: &Results{At: e.At}}, e.Body}
	}
	return nil
}

func (c Ctx) isState(m cell) bool {
	p, ok := m.Type.(VPrim)
	return ok && (p.Op == funcState.Op || p.Op == funcLent.Op)
}

// anyFunc is what a call of a func value waits for. What such a func waits for itself has to
// be fine then. So it's treated as a lock that the func has while it runs.
var anyFunc = point{forLock, "func value"}

var (
	funcState = VPrim{Op: "func state"}
	funcLent  = VPrim{Op: "func state for now"} // the caller gets it back
)

// ---- 1. A name for a few lines

// localFunc handles f := func(...) {...}, if f is only ever called.
func (c Ctx) localFunc(s *Assign, next func(Ctx) Term) Term {
	if !c.Owner || !s.Define || len(s.Names) != 1 || len(s.Values) != 1 || s.Names[0].Name == "_" || s.Type != nil {
		return nil
	}
	lit := asLit(s.Values[0])
	id := s.Names[0]
	if lit == nil || !c.onlyCalled(id.Name) {
		return nil
	}
	v := c.target(id, true)
	v.ID = c.level()
	in := c
	v.Closure = c.closure(lit, &in)
	t, _ := c.typ(lit.Type)
	v.Type = eval(c.Env, t)
	return next(c.add(v, VPrim{Op: opaque + id.Name}))
}

func (c Ctx) closure(lit *FuncLit, scope *Ctx) *closure {
	k := &closure{lit: lit, scope: scope}
	t, _ := c.typ(lit.Type)
	ty := eval(c.Env, t)
	k.params, k.results = signature(ty, len(lit.Type.Params))
	return k
}

// onlyCalled reports whether a name only comes up in calls, where it isn't in a contract.
func (c Ctx) onlyCalled(name string) bool {
	ok := true
	var walk func(any)
	walk = func(n any) {
		switch n := n.(type) {
		case *Ident:
			if n.Name == name {
				ok = false
			}
			return
		case *Assert:
			visit(n, func(m any) {
				if id, is := m.(*Ident); is && id.Name == name {
					ok = false
				}
			})
			return
		case *Assign:
			for _, id := range n.Names {
				// f := ... alone on the left is always a new variable
				if id.Name == name && !(n.Define && len(n.Names) == 1) {
					ok = false
				}
			}
			for _, v := range n.Values {
				walk(v)
			}
			return
		case *Go:
			if id, is := n.Call.Fn.(*Ident); is && id.Name == name {
				ok = false
			}
		case *StructLit:
			for _, v := range n.Values {
				walk(v)
			}
			return
		case *For:
			for _, e := range n.Invariants {
				walk(&Assert{X: e})
			}
		case *Call:
			if id, is := n.Fn.(*Ident); is && id.Name == name && !n.Bracket {
				for _, a := range n.Args {
					walk(a)
				}
				return
			}
		}
		children(n, walk)
	}
	walk(c.Body)
	return ok
}

// localCall finds what a call of such a name runs.
func (c Ctx) localCall(e Expr) *closure {
	call, ok := e.(*Call)
	if !ok || call.Bracket || !c.Owner || c.Spec {
		return nil
	}
	if id, ok := call.Fn.(*Ident); ok {
		if i := c.lookup(id.Name); i >= 0 {
			return c.Locals[i].Closure
		}
	}
	return nil
}

// runs checks the body of a closure as if it stood here.
func (c Ctx) runs(k *closure, at token.Pos, args []Value, then func(Ctx, []Value) Term) Term {
	in := c.inner()
	in.Erased = k.erased
	in.Locals = append([]Local(nil), c.Locals...)
	for i, l := range in.Locals {
		in.Locals[i].Hidden = l.ID >= k.scope.level() || k.scope.Locals[k.scope.current(l.ID)].Hidden
	}
	var params []Param
	for i, p := range k.lit.Type.Params {
		params = append(params, p)
		l := Local{Name: p.Name, Type: k.params[i], ID: in.level(), At: p.Type.Pos()}
		if k.lits != nil {
			l.Closure = k.lits[i]
		}
		in = in.add(l, args[i])
	}
	in.Assigned = maps.Clone(c.Assigned)
	in.note(k.lit.Body.List, params)
	in.Deferred = nil
	in, named := in.namedResults(k)
	back := func(c2 Ctx, out []Value) Term {
		c2.Locals = append([]Local(nil), c2.Locals...)
		for i := range c2.Locals {
			c2.Locals[i].Hidden = i >= c.level() || c.Locals[i].Hidden
		}
		for i := c.level(); i < len(c2.Locals); i++ { // new values of what was there before
			if l := c2.Locals[i]; l.ID < c.level() {
				c2.Locals[i].Hidden = c.Locals[c.current(l.ID)].Hidden
			}
		}
		c2.Return, c2.Want, c2.Break, c2.Continue, c2.Labels = c.Return, c.Want, c.Break, c.Continue, c.Labels
		c2.Deferred, c2.Scope, c2.Assigned, c2.Erased = c.Deferred, c.Scope, c.Assigned, c.Erased
		return then(c2, out)
	}
	return in.funcBody(k, named, back)
}

// namedResults declares the results that have names.
func (c Ctx) namedResults(k *closure) (Ctx, []int) {
	var ids []int
	if r, ok := k.lit.Type.Result.(*Results); ok {
		for i, p := range r.List {
			if p.Name == "_" {
				return c, nil
			}
			z := c.zero(k.results[i])
			if z == nil {
				fail(p.Type.Pos(), "a result with a name starts as zero, and that isn't allowed or not known here")
			}
			ids = append(ids, c.level())
			c = c.add(Local{Name: p.Name, Type: k.results[i], ID: c.level(), At: p.Type.Pos()}, z)
		}
	}
	return c, ids
}

// funcBody goes through the body of a closure, up to each of its ends.
func (c Ctx) funcBody(k *closure, named []int, then func(Ctx, []Value) Term) Term {
	end := k.lit.Body.End
	c.Want, c.Break, c.Continue, c.Labels = noResult, nil, nil, nil
	c.Return = func(c2 Ctx, e Expr) Term {
		at := end
		if e != nil {
			at = e.Pos()
		}
		done := func(c3 Ctx, out []Value) Term {
			for i, id := range named { // what is deferred can still change these
				c3 = c3.add(c3.Locals[id], out[i])
			}
			return c3.runDeferred(at, func(c4 Ctx) Term {
				out := slices.Clone(out)
				for i, id := range named {
					out[i] = c4.Env[c4.current(id)]
				}
				return then(c4, out)
			})
		}
		switch {
		case e == nil && len(named) > 0:
			var out []Value
			for _, id := range named {
				out = append(out, c2.Env[c2.current(id)])
			}
			return done(c2, out)
		case e == nil && len(k.results) > 0:
			fail(at, "a return without a value, or the end, can be reached here, but this func has a result")
		case e != nil && len(k.results) == 0:
			fail(at, "this func has no result, so it can't return one")
		case e == nil:
			return done(c2, nil)
		}
		return c2.values(e, k.results, done)
	}
	return c.stmts(k.lit.Body.List, func(c2 Ctx) Term { return c2.Return(c2, nil) })
}

// callLocal runs a call that localCall found.
func (c Ctx) callLocal(k *closure, e *Call, then func(Ctx, []Value) Term) Term {
	if len(e.Args) != len(k.params) || e.Spread {
		fail(e.Pos(), "this takes %s, not %d", plural(len(k.params), "argument"), len(e.Args))
	}
	var from func(c Ctx, i int, out []Value) Term
	from = func(c Ctx, i int, out []Value) Term {
		if i == len(e.Args) {
			return c.runs(k, e.Pos(), out, func(c Ctx, vals []Value) Term {
				c.Last = k.results
				return then(c, vals)
			})
		}
		return c.effect(c.named(e.Args[i]), k.params[i], func(c Ctx, t Term, _ Value) Term {
			return from(c, i+1, append(out[:i:i], eval(c.Env, t)))
		})
	}
	return from(c, 0, nil)
}

// ---- 2. Called while a call runs

// callsOf finds calls(f) in a contract, for a parameter.
func callsOf(d *Decl, name string) *Call { return saysOf(d, "calls", name) }

// keepsOf finds keeps(f, func(x T) bool { ... }). It says that f is kept and may be called at
// any time by anybody, as without it, but only with arguments for which that holds. A third argument
// says what f has to give. Its last parameters are the results of f.
func keepsOf(d *Decl, name string) *Call { return saysOf(d, "keeps", name) }

func saysOf(d *Decl, what, name string) *Call {
	for _, e := range conjuncts(d.Requires) {
		if call, ok := e.(*Call); ok && !call.Bracket && len(call.Args) > 0 {
			f, ok1 := call.Fn.(*Ident)
			x, ok2 := call.Args[0].(*Ident)
			if ok1 && ok2 && f.Name == what && x.Name == name {
				return call
			}
		}
	}
	return nil
}

// saysOwns reports whether a contract has owns(name) for one of its funcs.
func saysOwns(es []Expr, name string) bool {
	for _, e := range conjuncts(es) {
		if call, ok := e.(*Call); ok && !call.Bracket && len(call.Args) == 1 {
			f, ok1 := call.Fn.(*Ident)
			x, ok2 := call.Args[0].(*Ident)
			if ok1 && ok2 && f.Name == "owns" && x.Name == name {
				return true
			}
		}
	}
	return false
}

// calledArg gives the closure for argument i of a call, if the func only calls it until it
// returns.
func (c Ctx) calledArg(g *Global, args []argument, i int) (*FuncLit, *Call) {
	if g == nil || args[i].term != nil || args[i].bracket || g.param(args, i) == "" {
		return nil, nil
	}
	says := callsOf(g.Decl, g.param(args, i))
	if says == nil {
		return nil, nil
	}
	return c.litOf(args[i].Expr), says
}

// param is the name of the parameter for argument i of a call, or empty if that's a type or
// one of many.
func (g *Global) param(args []argument, i int) string {
	for _, a := range args {
		if a.bracket {
			i--
		}
	}
	if i < 0 || i >= len(g.Decl.Params) {
		return ""
	}
	return g.Decl.Params[i].Name
}

// typesFor works out the type arguments of a call that gets such a closure.
func (c Ctx) typesFor(e *Call, g *Global, id *Ident, args []argument) []argument {
	args = slices.Clone(args)
	if g == nil || len(g.Decl.TParams) == 0 || len(args) > 0 && args[0].bracket {
		return args
	}
	known := slices.Clone(args)
	any := false
	for i := range args {
		if lit, _ := c.calledArg(g, args, i); lit != nil {
			any = true
			known[i].term, known[i].typ = c.quote(VPrim{Op: opaque + "a func"}), c.funcType(lit)
		} else if args[i].term == nil && c.borrows(id, i) != "" {
			known[i].term, known[i].typ = c.peek(args[i].Expr)
		}
	}
	if !any {
		return args
	}
	in := c
	in.Uses, in.Named = nil, true
	known, _ = in.given(known)
	known = in.complete(e, id, g.Type, known, nil)
	return append(slices.Clone(known[:len(g.Decl.TParams)]), args...)
}

// litOf is e as a func literal, also if it's the name of a checked func.
func (c Ctx) litOf(e Expr) *FuncLit {
	if lit := asLit(e); lit != nil {
		return lit
	}
	name := ""
	switch x := e.(type) {
	case *Ident:
		if c.lookup(x.Name) >= 0 {
			return nil
		}
		name = x.Name
	case *Sel:
		q := c.qualified(x)
		if q == nil {
			return nil
		}
		name = q.Name
	}
	g := c.Globals[name]
	if g == nil || !g.checked() || len(g.Decl.TParams) > 0 || g.Decl.Any {
		return nil
	}
	lit := &FuncLit{Type: &FuncType{At: e.Pos(), Result: &Results{At: e.Pos(), List: g.Decl.Results}}, Body: &Block{End: e.Pos()}}
	call := &Call{Fn: e, End: e.Pos()}
	for i, p := range g.Decl.Params {
		id := fmt.Sprintf("·%d", i)
		lit.Type.Params = append(lit.Type.Params, Param{Name: id, Type: p.Type})
		call.Args = append(call.Args, &Ident{At: e.Pos(), Name: id})
	}
	if len(g.Decl.Results) > 0 {
		lit.Body.List = []Stmt{&Return{At: e.Pos(), X: call}}
	} else {
		lit.Body.List = []Stmt{&Do{call}}
	}
	if len(g.Decl.Results) == 1 {
		lit.Type.Result = g.Decl.Results[0].Type
	} else {
		for i := range lit.Type.Result.(*Results).List {
			lit.Type.Result.(*Results).List = slices.Clone(lit.Type.Result.(*Results).List)
			lit.Type.Result.(*Results).List[i].Name = "_"
		}
	}
	return lit
}

// runArgs checks the closures that a call gets, each as a loop. then goes on with the call.
func (c Ctx) runArgs(e *Call, g *Global, id *Ident, args []argument, then func(Ctx, []argument) Term) Term {
	args = c.typesFor(e, g, id, args)
	var from func(c Ctx, i int) Term
	from = func(c Ctx, i int) Term {
		if i == len(args) {
			return then(c, args)
		}
		lit, says := c.calledArg(g, args, i)
		if lit == nil {
			return from(c, i+1)
		}
		scope := c
		k := c.closure(lit, &scope)
		at := args[i].Expr.Pos()
		run := &runLit{At: at, Lit: lit, run: k, what: says.Args[1:]}
		frame := c.argFrame(g, args)
		run.in = &frame
		run.used = c.sharedArgs(g, id, args, i, lit, says)
		c.Cells++
		more := VPrim{Op: opaque + "called again " + c.show(VLit{int64(c.Cells)})}
		loop := &For{At: at, Cond: &Known{at, more, vBool}, Finite: true, Body: &Block{List: []Stmt{run}, End: lit.Body.End}}
		uses, before := map[int]bool{}, c.Uses
		c.Uses = uses
		return c.stmts([]Stmt{loop}, func(c Ctx) Term {
			c.Uses = before
			for id, more := range uses {
				if before != nil {
					before[id] = before[id] || more
				}
			}
			ty := c.funcType(lit)
			c = c.hidden("the func"+c.onLine(at), ty)
			args := slices.Clone(args)
			args[i].term, args[i].typ = c.quote(c.Env[c.level()-1]), ty
			busy := maps.Clone(c.Busy)
			if busy == nil {
				busy = map[int]token.Pos{}
			}
			for id := range uses {
				if !frame.allows(says, id) {
					busy[id] = at
				}
			}
			c.Busy = busy
			return c.runArgsFrom(e, g, id, args, i+1, then)
		})
	}
	return from(c, 0)
}

// sharedArgs looks for slices and maps that a call gets, and the func literal that is argument
// k uses too. It gives the arguments that calls(f, owns(x)) allows for.
func (c Ctx) sharedArgs(g *Global, f *Ident, args []argument, k int, lit *FuncLit, says *Call) (used []Expr) {
	allowed := map[string]bool{}
	for _, e := range conjuncts(says.Args[1:]) {
		if call, ok := e.(*Call); ok && len(call.Args) == 1 {
			if x, ok := call.Args[0].(*Ident); ok {
				allowed[x.Name] = true
			}
		}
	}
	writes := map[string]bool{}
	for _, id := range c.changedBy(lit) {
		writes[id.Name] = true
	}
	of := func(l Local) *alias {
		if l.View != nil {
			return l.View
		}
		return &alias{id: l.ID}
	}
	for j, a := range args {
		name := g.param(args, j)
		if j == k || name == "" || a.Expr == nil || asLit(a.Expr) != nil {
			continue
		}
		if allowed[name] {
			used = append(used, a.Expr)
			continue
		}
		owned := borrowed(g.Decl, name) == "owns"
		visit(a.Expr, func(n any) {
			id, ok := n.(*Ident)
			if !ok || c.lookup(id.Name) < 0 || !lends(c.Locals[c.lookup(id.Name)].Type) {
				return
			}
			l := c.Locals[c.lookup(id.Name)]
			visit(lit.Body, func(m any) {
				x, ok := m.(*Ident)
				if !ok || c.lookup(x.Name) < 0 {
					return
				}
				o := of(c.Locals[c.lookup(x.Name)])
				if p := c.pointedAt(c.Env[c.lookup(x.Name)]); p != nil {
					o = p.view
				}
				if (owned || writes[x.Name]) && !c.apart(o, of(l)) {
					fail(x.At, "%s gets %s, and this func uses it too while %s runs", f.Name, id.Name, f.Name)
				}
			})
		})
	}
	return used
}

// anyValue forgets what is in an argument, except for its length.
func (c Ctx) anyValue(e Expr) Ctx {
	t, ty := c.peek(e)
	v := eval(c.Env, t)
	if isPointer(ty) {
		i := c.find(v)
		if i < 0 {
			return c // taking it reports that
		}
		c = c.hidden(c.Held[i].name(c), c.Held[i].Type)
		c.Held = slices.Clone(c.Held)
		c.Held[i].Val = c.Env[c.level()-1]
		return c
	}
	id, ok := e.(*Ident)
	if !ok || !lends(ty) || c.Locals[c.lookup(id.Name)].View != nil {
		return c
	}
	c = c.unknown(c.Locals[c.lookup(id.Name)])
	now := c.Env[c.level()-1]
	if isSlice(ty) {
		return c.assume(prim("==", prim("len", now), prim("len", v)), true)
	}
	return c.assume(sameKey(vBool, prim("made", now), prim("made", v)), true)
}

func (m cell) name(c Ctx) string { return "(" + c.show(m.Ptr) + " while the call runs)" }

func (c Ctx) runArgsFrom(e *Call, g *Global, id *Ident, args []argument, i int, then func(Ctx, []argument) Term) Term {
	return c.runArgs(e, g, id, args, then) // those that ran have a term now
}

func (c Ctx) funcType(lit *FuncLit) Value {
	t, _ := c.typ(lit.Type)
	return eval(c.Env, t)
}

// argFrame is where the contract of g is said, as far as the arguments are known already.
func (c Ctx) argFrame(g *Global, args []argument) Ctx {
	var params []Local
	var vals Env
	ty := g.Type
	for i := range args {
		pi, ok := ty.(VPi)
		if !ok {
			break
		}
		var v Value = VLit{false}
		if c.calledLit(g, args, i) {
			v = VPrim{Op: opaque + "a func"}
		} else {
			try(func() {
				in := c
				in.Named = true
				t, ty := Term(nil), Value(nil)
				if args[i].term != nil {
					t, ty = args[i].term, args[i].typ
				} else if args[i].bracket {
					t = in.check(args[i].Expr, pi.Dom)
				} else {
					t, ty = in.peek(args[i].Expr)
				}
				v = eval(c.Env, t)
				if ty != nil && isIface(pi.Dom) && !isIface(ty) {
					if tag, ok := in.tag(ty); ok {
						if !slices.ContainsFunc(c.InIfaces, func(x Value) bool { return sameType(c.Checker, x, ty) }) {
							c.Checker.InIfaces = append(c.InIfaces, ty)
						}
						v = prim("boxed", VLit{tag}, v)
					}
				}
			})
		}
		params, vals = append(params, Local{Name: pi.Name, Type: pi.Dom}), append(vals, v)
		ty = pi.Cod(v)
	}
	return c.frame(params, vals)
}

func (c Ctx) calledLit(g *Global, args []argument, i int) bool {
	lit, _ := c.calledArg(g, args, i)
	return lit != nil
}

// allows reports whether calls(f, owns(p)) is about the memory with this ID.
func (c Ctx) allows(says *Call, id int) bool {
	for _, e := range conjuncts(says.Args[1:]) {
		if _, ok := e.(*FuncLit); ok {
			continue
		}
		k := c.claim(e)
		if k.kind == "" || k.ptr == nil {
			continue
		}
		if i := c.find(k.ptr); i >= 0 && c.Held[i].ID == id {
			return true
		}
	}
	return false
}

// runLit is one round of such a loop.
func (c Ctx) runLit(s *runLit, next func(Ctx) Term) Term {
	var args []Value
	for i, ty := range s.run.params {
		name := s.Lit.Type.Params[i].Name
		if strings.HasPrefix(name, "·") || name == "_" {
			name = "argument " + fmt.Sprint(i+1)
		}
		c = c.hidden(name, ty)
		args = append(args, c.Env[c.level()-1])
	}
	for _, e := range s.used {
		c = c.anyValue(e)
	}
	for _, e := range conjuncts(s.what) {
		f, ok := e.(*FuncLit)
		if !ok {
			if s.in.claim(e).kind == "" {
				fail(e.Pos(), "calls(f, x) needs a func with the parameters of f here, or owns(p)")
			}
			continue
		}
		if len(f.Type.Params) != len(args) {
			fail(e.Pos(), "this needs the same parameters as the func that it's about")
		}
		in := *s.in
		t, _ := in.infer(f)
		v := eval(in.Env, t)
		for _, a := range args {
			v = apply(v, a)
		}
		c = c.learnValue(v)
	}
	outside := c.InFunc
	c.InFunc = true
	return c.runs(s.run, s.At, args, func(c Ctx, _ []Value) Term {
		c.InFunc = outside
		return next(c)
	})
}

// ---- 3. Kept

// pureLit reports whether a func literal is one that the theory has.
func (c Ctx) pureLit(e Expr) bool {
	lit, ok := e.(*FuncLit)
	if !ok || len(lit.Type.Params) == 0 {
		return false
	}
	if _, ok := lit.Type.Result.(*Results); ok {
		return false
	}
	c.Uses = nil
	return try(func() { c.infer(lit) }) == nil
}

// putAway checks a literal that anybody may call at any time, and gives a value for it.
func (c Ctx) putAway(lit *FuncLit, want Value, then func(Ctx, Term, Value) Term) Term {
	ty := c.funcType(lit)
	at := lit.Pos()
	if want != nil {
		c.fits(lit, ty, want)
	}
	scope := c
	k := c.closure(lit, &scope)
	in := c.inner()
	in.Literal = c.level()
	in.Assigned = maps.Clone(c.Assigned)
	in.note(lit.Body.List, lit.Type.Params)
	in.Memory = Memory{Owner: true, Shared: c.Shared, InFunc: true, Gave: c.newList()}
	for _, m := range c.Held {
		if m.Frozen { // it stays that way
			in.Held = append(in.Held, m)
		}
		if c.isState(m) {
			in.Gone = append(in.Gone, gone{ptr: m.Ptr, at: at})
		}
	}
	if c.logging() {
		log := c.newLog(&Decl{Name: fmt.Sprint("·", at, " ", len(c.Logs)), Body: lit.Body})
		in.Thread = in.begins("the func"+c.onLine(at), "", log)
		defer in.Thread.finish(nil)
	}
	var own []string
	for _, id := range c.changedBy(lit) {
		i := c.lookup(id.Name)
		if slices.Contains(own, id.Name) || id.Inside && isPointer(c.Locals[i].Type) {
			continue
		}
		if l := c.Locals[i]; i < c.Literal || l.Borrow != "" || l.View != nil {
			fail(id.At, "this func is kept, and %s belongs to somebody else, so it can't be changed here", id.Name)
		}
		if used := c.usedElsewhere(id.Name, c.Locals[i].At, lit); used.IsValid() {
			fail(id.At, "this func is kept, and may run at any time. It changes %s, which is also used%s, so that could be a race. Put %s in a struct with a mutex", id.Name, c.onLine(used), id.Name)
		}
		own = append(own, id.Name)
		in = in.unknown(c.Locals[i])
	}
	for i, p := range lit.Type.Params {
		in = in.hidden(p.Name, k.params[i])
		in.Locals[in.level()-1] = Local{Name: p.Name, Type: k.params[i], ID: in.level() - 1, At: p.Type.Pos(), Impure: isFunc(k.params[i])}
	}
	if says := c.Promised[lit]; says != nil {
		in = in.mayRelyOn(says[0].(*FuncLit), k)
	}
	args := in.Env[in.level()-len(k.params) : in.level() : in.level()]
	in, named := in.namedResults(k)
	in.funcBody(k, named, func(c Ctx, out []Value) Term {
		c.settled(lit.Body.End, nil)
		for _, m := range c.Held {
			if m.mustUnlock() {
				c.stillLocked(lit.Body.End, m)
			}
		}
		for i, v := range out {
			c.mayHave(lit.Body.End, v, k.results[i])
		}
		if says := c.Promised[lit]; len(says) > 1 {
			c.hasToGive(lit, says[1].(*FuncLit), k, append(args, out...))
		}
		c.ended(lit.Body.End, out)
		return done
	})
	c = c.hidden("the func"+c.onLine(at), ty)
	p := c.Env[c.level()-1]
	c = c.assume(prim("same", p, nilFunc(ty)), false)
	if len(own) > 0 {
		c = c.hold(cell{Ptr: p, Val: VLit{true}, Type: funcState})
	}
	if !neverPure(ty) {
		c.hasImpure(at)
	}
	return then(c, c.quote(p), ty)
}

// mayRelyOn gives a kept func what keeps(f, says) promises about its arguments, which are the
// last variables of c.
func (c Ctx) mayRelyOn(says *FuncLit, k *closure) Ctx {
	f, x := c.saying(says, k.params, c.Env[len(c.Env)-len(k.params):])
	return f.give([]Expr{x}, "").unframe(c)
}

// hasToGive is for the other end of such a func.
func (c Ctx) hasToGive(lit, says *FuncLit, k *closure, vals []Value) {
	f, x := c.saying(says, append(k.params[:len(k.params):len(k.params)], k.results...), vals)
	f.take([]Expr{x}, lit.Pos(), "what this func has to give", "this func", readable(c.Held))
}

// saying gives what a func in keeps says, and where that makes sense.
func (c Ctx) saying(says *FuncLit, types, vals []Value) (Ctx, Expr) {
	if len(says.Type.Params) != len(types) {
		fail(says.Pos(), "this needs the same parameters as the func that it's about. The last func in keeps also has its results")
	}
	ret, ok := says.Body.List[0].(*Return)
	if !ok || len(says.Body.List) != 1 || ret.X == nil {
		fail(says.Pos(), "keeps needs a func with nothing but a return")
	}
	var params []Local
	for i, p := range says.Type.Params {
		params = append(params, Local{Name: p.Name, Type: types[i]})
	}
	return c.frame(params, vals), ret.X
}

// changedBy lists the variables around a func literal that it assigns to, or changes the
// elements of.
func (c Ctx) changedBy(lit *FuncLit) []*Ident {
	own := names(lit.Type.Params)
	if r, ok := lit.Type.Result.(*Results); ok {
		own = append(own, names(r.List)...)
	}
	return slices.DeleteFunc(c.assigned(lit.Body.List, own...), func(id *Ident) bool {
		return c.lookup(id.Name) < 0 || slices.Contains(own, id.Name)
	})
}

func names(ps []Param) (out []string) {
	for _, p := range ps {
		out = append(out, p.Name)
	}
	return out
}

// usedElsewhere finds a use of a variable that could come after lit was made, outside of it.
func (c Ctx) usedElsewhere(name string, declared token.Pos, lit *FuncLit) (found token.Pos) {
	from, to := lit.Pos(), lit.Body.End
	visit(c.Body, func(n any) {
		switch n := n.(type) {
		case *For:
			if n.At <= from && to <= n.Body.End && declared < n.At {
				found = from // each round makes another one
			}
		case *Ident:
			if n.Name == name && (n.At > to || n.At < from && c.before(n.At, from)) {
				found = n.At
			}
		}
	})
	return found
}

// before reports whether a use at one place could come after another that is behind it.
func (c Ctx) before(use, at token.Pos) bool {
	again := false
	visit(c.Body, func(n any) {
		switch n := n.(type) {
		case *For:
			again = again || n.At <= use && at <= n.Body.End && false
		case *Routine:
			again = again || n.At <= use && use <= n.Body.End
		case *FuncLit:
			again = again || n.Pos() <= use && use <= n.Body.End
		}
	})
	return again
}

// isPure reports whether a func value surely gives the same answer each time.
func (c Ctx) isPure(v Value) bool {
	switch v := v.(type) {
	case VVar:
		return v.Level < len(c.Locals) && !c.Locals[v.Level].Impure
	case VLam:
		return true
	case VPrim:
		return false
	case VElim:
		return false
	}
	return true
}

// valueCall finds a call of a func value that isn't pure. It gives the value and its type.
func (c Ctx) valueCall(e Expr) (*Call, Value, Value) {
	call, ok := e.(*Call)
	if !ok || call.Bracket || !c.Owner || c.Spec {
		return nil, nil, nil
	}
	switch f := call.Fn.(type) {
	case *Ident:
		if i := c.lookup(f.Name); i < 0 || c.Locals[i].Closure != nil || !isFunc(c.Locals[i].Type) || i < c.Literal && c.Assigned[f.Name] {
			return nil, nil, nil
		}
	case *Sel:
		if q := c.qualified(f); q != nil {
			if g := c.Globals[q.Name]; g.Decl.Sort != "var" || !isFunc(g.Type) {
				return nil, nil, nil
			}
			break
		}
		_, field := c.fieldOf(f)
		if !field {
			return nil, nil, nil
		}
	case *Call:
		if !f.Bracket {
			return nil, nil, nil
		}
		if _, ok := f.Fn.(*Ident); ok && c.lookup(f.Fn.(*Ident).Name) < 0 {
			return nil, nil, nil
		}
	default:
		return nil, nil, nil
	}
	in := c
	in.Named = true
	var v, ty Value
	uses := c.Uses
	in.Uses = nil
	if try(func() { t, y := in.peek(call.Fn); v, ty = eval(c.Env, t), y }) != nil || !isFunc(ty) {
		return nil, nil, nil
	}
	in.Uses = uses
	if !neverPure(ty) && c.isPure(v) {
		return nil, nil, nil
	}
	return call, v, ty
}

// fieldOf reports whether x.f is a field.
func (c Ctx) fieldOf(f *Sel) (ty Value, ok bool) {
	in := c
	in.Uses, in.Named = nil, true
	if try(func() { _, ty = in.peek(f.X) }) != nil {
		return nil, false
	}
	if isPointer(ty) {
		ty = ty.(VPrim).Args[0]
	}
	d, is := ty.(VData)
	if !is || !d.D.Struct || d.D.field(f.Name) < 0 {
		return nil, false
	}
	return eval(d.Args, d.D.Cons[0].Fields[d.D.field(f.Name)]), true
}

// callValue calls it. Nothing is known about what it gives.
func (c Ctx) callValue(call *Call, f, ty Value, then func(Ctx, []Value) Term) Term {
	c.peek(call.Fn) // this counts as reading it
	params, outs := signature(ty, arity(ty))
	if len(call.Args) != len(params) || call.Spread {
		fail(call.Pos(), "this takes %s, not %d", plural(len(params), "argument"), len(call.Args))
	}
	if n := nilFunc(ty); !c.surelyMade(f) {
		c.mustProve(call.Pos(), "that this func isn't nil", negate(prim("same", f, n)))
	}
	var from func(c Ctx, i int) Term
	from = func(c Ctx, i int) Term {
		if i < len(params) {
			return c.effect(c.named(call.Args[i]), params[i], func(c Ctx, _ Term, _ Value) Term { return from(c, i+1) })
		}
		if i := c.find(f); i >= 0 {
			if len(c.Held[i].Readers) > 0 || c.Held[i].Read {
				c.race(call.Pos(), c.Held[i], "can't prove that nobody else calls this at the same time")
			}
			c.used(c.Held[i], true)
		} else if c.gaveAway(f) {
			fail(call.Pos(), "possible race: this func has variables of its own, and somebody else has it by now")
		}
		c.waitsFor(call.Pos(), option{point: anyFunc})
		var vals []Value
		for i, r := range outs {
			name := resultOf + c.text(argument{Expr: call.Fn})
			if i > 0 {
				name = "result " + fmt.Sprint(i+1) + strings.TrimPrefix(name, "result")
			}
			c = c.hidden(name, r)
			vals = append(vals, c.Env[c.level()-1])
		}
		c.Last = outs
		return then(c, vals)
	}
	return from(c, 0)
}

// callsOther reports a call of a func value in a place where only pure ones can be called.
func (c Ctx) callsOther(head Expr, v, ty Value) {
	if _, field := v.(VElim); field && !neverPure(ty) && (!c.Owner || c.Spec) {
		if !c.PureCall.IsValid() {
			c.PureCall = head.Pos()
		}
		return // unless one that isn't pure is put away somewhere, see mixed
	}
	if p, ok := v.(VPrim); ok && !strings.HasPrefix(p.Op, opaque) && !neverPure(ty) && !c.Owner {
		return
	}
	fail(head.Pos(), "this func may give another answer each time, so it can't be used here")
}

// mixed makes sure that contracts don't call funcs in fields if some of those aren't pure.
func (ck *Checker) mixed() {
	if ck.Impure.IsValid() && ck.PureCall.IsValid() {
		fail(ck.PureCall, "this calls a func from a field, and takes it for a pure one. But a func that isn't pure is put away%s", ck.newCtx(&Decl{}).onLine(ck.Impure))
	}
}

// hasImpure notes that a func that isn't pure, or nil, has the type of a pure one.
func (ck *Checker) hasImpure(at token.Pos) {
	if !ck.Impure.IsValid() {
		ck.Impure = at
	}
}

func (c Ctx) gaveAway(f Value) bool {
	return slices.ContainsFunc(c.Gone, func(g gone) bool { return equal(c.level(), g.ptr, f) })
}

// surelyMade reports whether a func value comes from a literal here, or from a parameter that
// is called.
func (c Ctx) surelyMade(f Value) bool {
	if _, ok := f.(VLam); ok {
		return true
	}
	v, ok := f.(VVar)
	return ok && (strings.HasPrefix(v.Name, "the func on") || c.find(f) >= 0)
}

func nilFunc(ty Value) Value { return prim("nil", ty) }

// mayHave makes sure that a func value isn't given to a second one, if only one can have it.
func (c Ctx) mayHave(at token.Pos, v, ty Value) {
	if !c.Owner || c.Named || c.Spec || !isFunc(ty) {
		return
	}
	if i := c.find(v); i >= 0 && c.isState(c.Held[i]) {
		if equal(c.level(), c.Held[i].Type, funcLent) {
			fail(at, "the caller only lent this func, because the contract says calls(...), so it can't be kept")
		}
		fail(at, "this func has variables of its own, so only one can have it. To return it, write ensures owns(result). It can't be put away yet")
	}
}
