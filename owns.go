package main

// owns.go: funcs that change memory.
//
//	checked func Deposit(acc *Account, n int)
//		preserves owns(acc)
//		ensures acc.Balance == old(acc.Balance) + n
//	{
//		acc.Balance += n
//	}
//
// The theory knows nothing of memory, and that stays so. This is a layer on top.
// A checked func is run on unknown inputs, one path through it at a time. Next to
// the variables, the checker keeps a list of the memory that the func holds: for
// each pointer, what it points to right now. That is an ordinary value of the
// theory, so pure funcs and the prover work on it as always. An assignment
// replaces it in the list.
//
// Holding memory isn't a fact. A fact can be used twice, and this can't. All that
// ever happens to it is:
//
//	take    prove a contract, and hand over what it owns
//	give    assume a contract, and get what it owns
//
// A call takes the requires and gives the ensures. So will the rest: `go` takes,
// `Wait` gives, `Unlock` and a send take, `Lock` and a receive give.
//
// This is separation logic. In papers, owns(p) is written p ↦ v.
//
// A checked func may run forever. What it ensures is true if it returns.

import (
	"fmt"
	"go/token"
	"strings"
)

// Memory is the part of a Ctx that is about memory.
type Memory struct {
	Owner bool    // inside a checked func
	Later bool    // inside a func literal in one
	Spec  bool    // in a contract, which is erased
	Held  []cell  // what we hold: no two of these overlap, except to read
	Entry *[]cell // what was held when the function was called, for old
	Gone  []gone

	// For goroutines, see routines.go.
	Started []*routine   // those that a Wait will wait for
	Uses    map[int]bool // the memory used so far, by ID: true if it was more than reading
	Again   bool         // the code was checked before

	// For mutexes, see locks.go.
	Shared   []share      // what we may lock. This is a fact, so it's never used up
	Deferred []gone       // what will be unlocked at the end
	Outer    map[int]bool // inside a goroutine: what the code around it held, by ID
	Locks    *[]gone      // inside a goroutine: what it locks
}

// cell is memory for one value.
type cell struct {
	Ptr, Val Value
	Type     Value // of Val
	Read     bool  // only to read
	Lent     bool  // while taking: somebody is going to read it
	ID       int
	Locked   token.Pos   // where its mutex was locked, if that was in this func
	Readers  []token.Pos // where goroutines were started that may be reading it
}

// gone says who took a pointer, for error messages.
type gone struct {
	ptr      Value
	who      string // or nobody, for a goroutine
	at       token.Pos
	unlocked bool
}

func (g *Global) checked() bool { return g.Decl != nil && g.Decl.Kind == "checked" }

// noResult is the type of the result of a func that has none.
var noResult = VPrim{Op: "no result"}

// done stands for the rest of a checked func. There is no term for it, because
// the theory can't express it.
var done Term = TLit{true}

func isPointer(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && p.Op == "*"
}

// null is nil, as a value of the pointer type ty.
func null(ty Value) Value { return prim("nil", ty.(VPrim).Args[0]) }

// ---- Declarations

// checked checks a checked func. c has its parameters.
func (ck *Checker) checked(d *Decl, c Ctx, doms []Term, kinds []kind) {
	for i, k := range kinds {
		if k != kindType {
			fail(d.TParams[i].Type.Pos(), "a checked func can only have ordinary types in [ ] for now")
		}
	}
	for _, n := range []string{"owns", "reads", "shared", "old"} {
		if ck.Globals[n] != nil {
			fail(d.At, "%s is declared in this package, so contracts can't use its usual meaning", n)
		}
	}
	var typ Term = TPrim{Op: noResult.Op}
	if d.Result != nil {
		typ, _ = c.typ(d.Result)
		if len(d.Ensures) > 0 && c.lookup("result") >= 0 {
			fail(d.Ensures[0].Pos(), "a parameter is called result, so ensures can't tell them apart")
		}
	}
	result := eval(c.Env, typ)
	all := append(append([]Param(nil), d.TParams...), d.Params...)
	for i := len(all) - 1; i >= 0; i-- {
		typ = TPi{all[i].Name, doms[i], typ}
	}
	// A checked func can call itself: it promises nothing if it never returns.
	ck.Globals[d.Name] = &Global{Type: eval(nil, typ), Arity: len(all), Kinds: kinds, Decl: d}

	params, vals := c.Locals, c.Env
	c.Owner = true
	c = c.give(d.Requires, "")
	entry := c.Held
	c.Entry = &entry

	// The ensures has to make sense by itself, for callers who see nothing else.
	post := c
	post.Held = readable(c.Held)
	if d.Result != nil {
		post = post.bind("result", result)
	}
	post.give(d.Ensures, "")

	c.body(d.Body, result, func(c Ctx, e Expr) Term {
		at := d.Body.End
		if e != nil {
			at = e.Pos()
		}
		if (e == nil) != (d.Result == nil) {
			if e == nil {
				fail(at, "a return without a value, or the end, can be reached here, but %s has a result", d.Name)
			}
			fail(at, "%s has no result, so it can't return one", d.Name)
		}
		finish := func(c Ctx, t Term, _ Value) Term {
			// The parameters in it are the ones the caller passed in.
			f := c.frame(params, vals)
			if d.Result != nil {
				f = f.add(Local{Name: "result", Type: result, ID: f.level()}, eval(c.Env, t))
			}
			c = c.runDeferred(at)
			c.settled(at, nil)
			f.Held, f.Gone = c.Held, c.Gone
			f = f.take(d.Ensures, at, "what is ensured here", d.Name, readable(c.Held))
			for _, m := range f.Held {
				if hasMutex(m.Type) && !m.Read {
					f.stillLocked(at, m)
				}
			}
			return done
		}
		if e == nil {
			return finish(c, nil, nil)
		}
		return c.effect(e, result, finish)
	})
}

func readable(held []cell) (out []cell) {
	for _, m := range held {
		if m.Read {
			out = append(out, m)
		}
	}
	return out
}

// frame hides all variables and adds others, to look at a contract from outside
// the func that it belongs to.
func (c Ctx) frame(params []Local, vals Env) Ctx {
	c.Locals = append([]Local(nil), c.Locals...)
	for i := range c.Locals {
		c.Locals[i].Hidden = true
	}
	for i, l := range params {
		c = c.add(Local{Name: l.Name, Type: l.Type, ID: c.level(), Kind: l.Kind}, vals[i])
	}
	c.Spec, c.Literal, c.Assigned = true, 0, map[string]bool{}
	return c
}

// unframe goes back to the variables of outer.
func (c Ctx) unframe(outer Ctx) Ctx {
	c.Locals = append(append([]Local(nil), outer.Locals...), c.Locals[outer.level():]...)
	for i := outer.level(); i < len(c.Locals); i++ {
		c.Locals[i].Hidden = true
	}
	c.Spec, c.Literal, c.Assigned, c.Entry = outer.Spec, outer.Literal, outer.Assigned, outer.Entry
	return c
}

// ---- Contracts

// conjuncts splits a && b && c. Ownership can only be one of those: under an ||
// or a !, it wouldn't be clear who has it.
func conjuncts(es []Expr) (out []Expr) {
	for _, e := range es {
		if b, ok := e.(*Binary); ok && b.Op == token.LAND {
			out = append(out, conjuncts([]Expr{b.L, b.R})...)
		} else {
			out = append(out, e)
		}
	}
	return out
}

// claim recognises owns(p) and reads(p), and gives the pointer p.
func (c Ctx) claim(e Expr) (kind string, x Expr, ptr, elem Value) {
	call, ok := e.(*Call)
	if !ok || call.Bracket {
		return "", nil, nil, nil
	}
	id, ok := call.Fn.(*Ident)
	if !ok || id.Name != "owns" && id.Name != "reads" && id.Name != "shared" || c.lookup(id.Name) >= 0 {
		return "", nil, nil, nil
	}
	if len(call.Args) != 1 {
		fail(id.At, "%s needs one argument, as in %s(p)", id.Name, id.Name)
	}
	t, ty := c.infer(call.Args[0])
	if !isPointer(ty) {
		fail(call.Args[0].Pos(), "%s needs a pointer, but this has type %s", id.Name, c.show(ty))
	}
	elem = ty.(VPrim).Args[0]
	if id.Name == "shared" && !hasMutex(elem) {
		fail(call.Args[0].Pos(), "shared needs a pointer to a struct with a sync.Mutex, but this has type %s", c.show(ty))
	}
	return id.Name, call.Args[0], eval(c.Env, t), elem
}

// give assumes a contract. What it owns is added to what is held. from says
// where it comes from, and is empty for the contract of the func being checked.
func (c Ctx) give(es []Expr, from string) Ctx {
	spec := c.Spec
	c.Spec = true
	for _, e := range conjuncts(es) {
		kind, x, ptr, elem := c.claim(e)
		if kind == "" {
			c = c.learnValue(eval(c.Env, c.check(e, vBool)))
			continue
		}
		if kind == "shared" {
			c = c.share(ptr, elem)
			c = c.assume(prim("same", ptr, prim("nil", elem)), false)
			continue
		}
		read := kind == "reads"
		if read && c.Entry != nil {
			fail(e.Pos(), "write requires reads(...) and leave it out of ensures: what is only read goes back by itself")
		}
		for _, m := range c.Held {
			if equal(c.level(), m.Ptr, ptr) && !(read && m.Read) {
				fail(e.Pos(), "%s is already held here, and it can't be held twice", c.show(ptr))
			}
		}
		// We don't know what is there, only its type.
		name := c.show(ptr)
		if id, ok := x.(*Ident); ok && from != "" && id.Name == "result" {
			name = "(" + name + ")"
		} else if from != "" {
			name = "(" + name + " after " + from + ")"
		} else if id, ok := x.(*Ident); ok {
			name = id.Name
		}
		c = c.hidden(name, elem)
		c = c.hold(cell{Ptr: ptr, Val: c.Env[c.level()-1], Type: elem, Read: read})
		c = c.assume(prim("same", ptr, prim("nil", elem)), false)
	}
	c.Spec = spec
	return c
}

// learnValue assumes v. If v says that something in memory equals some x, then x
// takes its place there: that says the same, and is easier to compute with.
func (c Ctx) learnValue(v Value) Ctx {
	c = c.assume(v, true)
	c.Held = append([]cell(nil), c.Held...)
	var visit func(v Value)
	visit = func(v Value) {
		if both, ok := v.(VIf); ok { // a && b
			if e, ok := both.Else.(VLit); ok && e.V == false {
				visit(both.Cond)
				visit(both.Then)
			}
			return
		}
		eq, ok := v.(VPrim)
		if !ok || eq.Op != "==" && eq.Op != "same" {
			return
		}
		for i, m := range c.Held {
			for k, x := range eq.Args {
				if with, ok := c.replaceUnknown(m.Val, x, eq.Args[1-k]); ok {
					c.Held[i].Val = with
					return
				}
			}
		}
	}
	visit(v)
	return c
}

// replaceUnknown puts y in the place of x, if x is all of v or one of its fields,
// and nothing is known about it.
func (c Ctx) replaceUnknown(v, x, y Value) (Value, bool) {
	switch u := x.(type) {
	case VVar:
	case VElim:
		if _, ok := u.X.(VVar); !ok || !u.D.Struct {
			return nil, false
		}
		s, ok := v.(VCon)
		if !ok {
			if !equal(c.level(), v, u.X) {
				return nil, false
			}
			s = VCon{C: u.D.Cons[0], Params: u.Params}
			for i := range u.D.Names {
				s.Args = append(s.Args, structField(u.D, u.Params, i, v))
			}
		}
		if s.C.D != u.D {
			return nil, false
		}
		s.Args = append([]Value(nil), s.Args...)
		for i, a := range s.Args {
			if _, stuck := a.(VElim); stuck && equal(c.level(), a, x) {
				s.Args[i] = y
				return s, true
			}
		}
		return nil, false
	default:
		return nil, false
	}
	if _, ok := v.(VVar); ok && equal(c.level(), v, x) {
		return y, true
	}
	return nil, false
}

// hidden adds an unknown value that the program has no name for.
func (c Ctx) hidden(name string, ty Value) Ctx {
	c = c.bind(name, ty)
	c.Locals[c.level()-1].Hidden = true
	return c
}

// hold adds memory. It doesn't overlap with what we have already, unless both are
// only for reading.
func (c Ctx) hold(m cell) Ctx {
	for _, o := range c.Held {
		if !o.Read || !m.Read {
			c = c.assume(prim("same", m.Ptr, o.Ptr), false)
		}
	}
	if m.ID == 0 {
		c.Cells++
		m.ID = c.Cells
	}
	n := len(c.Held)
	c.Held = append(c.Held[:n:n], m)
	return c
}

// take proves a contract, and removes what it owns from what is held. The
// contract itself only sees that, and what is in seen.
func (c Ctx) take(es []Expr, at token.Pos, what, who string, seen []cell) Ctx {
	in := c // in.Held is what the contract can see
	in.Held, in.Spec = seen, true
	rest := append([]cell(nil), c.Held...)
	for _, e := range conjuncts(es) {
		kind, _, ptr, elem := in.claim(e)
		if kind == "" {
			v := eval(in.Env, in.check(e, vBool))
			in.mustProve(at, what, v)
			in = in.assume(v, true)
			continue
		}
		from := in
		from.Held = rest
		if kind == "shared" {
			from.mayLock(at, ptr, elem, what, who)
			continue
		}
		i := from.find(ptr)
		if i < 0 && in.find(ptr) >= len(seen) {
			fail(at, "can't prove %s: %s(%s)\n    the same call already uses %s, and what is owned can't be used twice", what, kind, c.show(ptr), c.show(ptr))
		}
		if i < 0 {
			from.notHeld(at, ptr, what+": "+kind+"("+c.show(ptr)+")")
		}
		m := rest[i]
		if kind == "reads" {
			rest[i].Lent = true
			m.Read = true
		} else {
			if m.Read {
				fail(at, "can't prove %s: owns(%s)\n    this func may only read it, because its requires says reads and not owns", what, c.show(ptr))
			}
			if len(m.Readers) > 0 {
				c.race(at, m, "can't prove "+what+": owns("+c.show(ptr)+")")
			}
			if m.Lent {
				fail(at, "can't prove %s: owns(%s)\n    the same call also reads it, and nobody else may use what is owned", what, c.show(ptr))
			}
			rest = append(rest[:i], rest[i+1:]...)
			c.Gone = append(c.Gone[:len(c.Gone):len(c.Gone)], gone{ptr: ptr, who: who, at: at})
		}
		c.used(m, kind == "owns")
		in.Held = append(in.Held[:len(in.Held):len(in.Held)], m)
	}
	for i := range rest {
		rest[i].Lent = false // it comes back at the end of the call
	}
	c.Held = rest
	return c
}

// find looks for the memory that ptr points to. It must be certain which it is.
func (c Ctx) find(ptr Value) int {
	for i, m := range c.Held {
		if equal(c.level(), m.Ptr, ptr) {
			return i
		}
	}
	for i, m := range c.Held {
		if c.proves(prim("same", ptr, m.Ptr)) {
			return i
		}
	}
	return -1
}

// onLine says where something else happened that matters for an error.
func (c Ctx) onLine(at token.Pos) string {
	if c.File == nil {
		return ""
	}
	return fmt.Sprintf(" on line %d", c.File.Position(at).Line)
}

func (c Ctx) notHeld(at token.Pos, ptr Value, what string) {
	var held []string
	for _, m := range c.Held {
		held = append(held, map[bool]string{false: "owns", true: "reads"}[m.Read]+"("+c.show(m.Ptr)+")")
	}
	if held == nil {
		held = []string{"nothing"}
	}
	why, race := "", false
	for _, g := range c.Gone {
		if !equal(c.level(), g.ptr, ptr) && !c.proves(prim("same", g.ptr, ptr)) {
			continue
		}
		race = g.who == ""
		if g.unlocked {
			why = "\n    " + c.show(ptr) + " was unlocked" + c.onLine(g.at) + ", so somebody else may be using it"
		} else if race {
			why = "\n    the goroutine started" + c.onLine(g.at) + " has " + c.show(ptr) + ", and may still be using it"
		} else {
			why = "\n    " + g.who + " took " + c.show(ptr) + c.onLine(g.at) + ", and its ensures doesn't give it back"
		}
	}
	if s, ok := c.isShared(ptr); ok && why == "" {
		race = true
		why = "\n    " + c.show(ptr) + " is shared, so lock " + c.show(ptr) + "." + mutexOf(s.Type) + " first"
	}
	if race {
		fail(at, "possible race: can't prove %s%s", what, why)
	}
	fail(at, "can't prove %s\n    holds  %s%s", what, strings.Join(held, "\n           "), why)
}

// ---- Expressions

// load reads through the pointer p, which was written as x.
func (c Ctx) load(x Expr, p, ty Value) (Term, Value) {
	if c.Later {
		fail(x.Pos(), "a func literal can't look through a pointer, because what is there may change before it runs. Copy the value to a variable first")
	}
	if !c.Owner {
		fail(x.Pos(), "only a checked func can look through a pointer. What is there can change, and here the answer must always be the same")
	}
	i := c.find(p)
	if i < 0 {
		c.notHeld(x.Pos(), p, "that "+c.show(p)+" may be read here")
	}
	c.used(c.Held[i], false)
	return c.quote(c.Held[i].Val), ty.(VPrim).Args[0]
}

// deref handles *x: the type of pointers to x, or what x points to.
func (c Ctx) deref(e *Deref) (Term, Value) {
	c.Need = nil
	t, ty := c.infer(e.X)
	if u, ok := ty.(VUniv); ok {
		if u.Level > 0 || !smallType(eval(c.Env, t)) && !hasMutex(eval(c.Env, t)) {
			fail(e.At, "a pointer can only point to an ordinary type")
		}
		return TPrim{"*", []Term{t}}, VUniv{0}
	}
	if isPointer(ty) && hasMutex(ty.(VPrim).Args[0]) {
		fail(e.At, "this would copy the mutex too, so use the fields one by one")
	}
	if !isPointer(ty) {
		fail(e.At, "* needs a pointer, but this has type %s", c.show(ty))
	}
	return c.load(e.X, eval(c.Env, t), ty)
}

// old handles old(x), and reports owns and reads in the wrong place.
func (c Ctx) old(e *Call) (Term, Value) {
	id, ok := e.Fn.(*Ident)
	if !ok || e.Bracket || c.lookup(id.Name) >= 0 || c.Globals[id.Name] != nil {
		return nil, nil
	}
	switch id.Name {
	case "owns", "reads", "shared":
		if c.Spec {
			fail(id.At, "%s can only be joined to other conditions with &&, in a requires or ensures", id.Name)
		}
		fail(id.At, "%s only makes sense in the contract of a checked func", id.Name)
	case "old":
		if !c.Spec || c.Entry == nil {
			fail(id.At, "old only makes sense in what a checked func ensures, and in the invariants of its loops")
		}
		if len(e.Args) != 1 {
			fail(id.At, "old needs one argument, as in old(p.X)")
		}
		c.Held, c.Entry, c.Gone, c.Uses = *c.Entry, nil, nil, nil
		return c.infer(e.Args[0])
	}
	return nil, nil
}

// misplaced reports a checked func where only a value can be.
func (c Ctx) misplaced(id *Ident) {
	switch {
	case c.Spec:
		fail(id.At, "%s is a checked func, which can change memory, so a contract can't use it", id.Name)
	case c.Owner:
		fail(id.At, "%s can change memory, so give the call a line of its own: x := %s(...)", id.Name, id.Name)
	}
	fail(id.At, "%s is a checked func, which can change memory, so only a checked func can call it", id.Name)
}

// callee finds the checked func that e calls, if it does.
func (c Ctx) callee(e Expr) (*Global, *Ident, []argument) {
	call, ok := e.(*Call)
	if !ok || call.Bracket {
		return nil, nil, nil
	}
	var args []argument
	var head Expr = e
	for call, ok := head.(*Call); ok; call, ok = head.(*Call) {
		var these []argument
		for _, a := range call.Args {
			these = append(these, argument{Expr: a, bracket: call.Bracket})
		}
		args, head = append(these, args...), call.Fn
	}
	id, ok := head.(*Ident)
	if !ok || c.lookup(id.Name) >= 0 || c.Globals[id.Name] == nil || !c.Globals[id.Name].checked() {
		return nil, nil, nil
	}
	return c.Globals[id.Name], id, args
}

// effectful reports whether e does more than give a value.
func (c Ctx) effectful(e Expr) bool {
	_, address := e.(*AddressOf)
	g, _, _ := c.callee(e)
	return address || g != nil
}

// effect runs e, and then the rest with its value. want is the type that is
// needed, or nil.
func (c Ctx) effect(e Expr, want Value, then func(Ctx, Term, Value) Term) Term {
	fits := func(ty Value) {
		if want != nil {
			c.fits(e, ty, want)
		}
	}
	if a, ok := e.(*AddressOf); ok && c.Owner {
		lit, ok := a.X.(*StructLit)
		if !ok {
			fail(a.At, "& only works on a new struct for now, as in &T{...}")
		}
		t, elem := c.structLit(lit)
		ty := prim("*", elem)
		fits(ty)
		if hasMutex(elem) {
			return c.newShared(elem, ty, then)
		}
		// Nobody can have this pointer yet.
		out := c.hidden("&"+c.show(elem), ty)
		p := out.Env[c.level()]
		out = out.assume(prim("same", p, null(ty)), false)
		out = out.hold(cell{Ptr: p, Val: eval(c.Env, t), Type: elem})
		return then(out, out.quote(p), ty)
	}
	if g, id, args := c.callee(e); g != nil && c.Owner {
		out, t, ty := c.call(e.(*Call), g, id, args, want)
		fits(ty)
		return then(out, t, ty)
	}
	if want == nil {
		t, ty := c.infer(e)
		return then(c, t, ty)
	}
	return then(c, c.check(e, want), want)
}

// call takes what a func requires, forgets the rest of what it could change, and
// gives what it ensures.
func (c Ctx) call(e *Call, g *Global, id *Ident, args []argument, need Value) (Ctx, Term, Value) {
	args = c.complete(e, id, g.Type, args, need)
	if len(args) != g.Arity {
		fail(e.Pos(), "%s takes %s, not %d", id.Name, plural(g.Arity, "argument"), len(args))
	}
	ty := g.Type
	var vals Env
	var params []Local
	for i, a := range args {
		pi := ty.(VPi)
		v := eval(c.Env, c.arg(a, pi.Dom))
		l := Local{Name: pi.Name, Type: pi.Dom}
		if i < len(g.Kinds) {
			l.Kind = g.Kinds[i]
		}
		params, vals = append(params, l), append(vals, v)
		ty = pi.Cod(v)
	}
	before := c.Held
	f := c.frame(params, vals)
	f.Entry = nil
	f = f.take(g.Decl.Requires, e.Pos(), "what "+id.Name+" requires", id.Name, nil)
	f.Entry = &before
	var r Value = VLit{true} // unused if there is no result
	if g.Decl.Result != nil {
		f = f.hidden("result of "+id.Name, ty)
		r = f.Env[f.level()-1]
		f = f.add(Local{Name: "result", Type: ty, ID: f.level()}, r)
	}
	f = f.give(g.Decl.Ensures, id.Name)
	// If the ensures says what the result is, use that.
	for _, fact := range f.Facts[len(c.Facts):] {
		if eq, ok := fact.V.(VPrim); ok && fact.Is && (eq.Op == "==" || eq.Op == "same") {
			if equal(f.level(), eq.Args[0], r) {
				r = eq.Args[1]
			} else if equal(f.level(), eq.Args[1], r) {
				r = eq.Args[0]
			}
		}
	}
	return f.unframe(c), f.quote(r), ty
}

// ---- Statements

func (c Ctx) do(s *Do, next func(Ctx) Term) Term {
	if t := c.groupCall(s.Call, next); t != nil {
		return t
	}
	if t := c.mutexCall(s.Call, next); t != nil {
		return t
	}
	if g, _, _ := c.callee(s.Call); g == nil {
		c.infer(s.Call) // reports what is wrong with it, if anything is
		fail(s.Call.Pos(), "this call does nothing, because a pure func only gives a result")
	}
	if !c.Owner {
		c.infer(s.Call) // reports that this isn't the place
	}
	return c.effect(s.Call, nil, func(c Ctx, _ Term, _ Value) Term { return next(c) })
}

func (c Ctx) assignEffect(s *Assign, next func(Ctx) Term) Term {
	id := s.Names[0]
	if id.Name == "_" {
		fail(id.At, "_ isn't supported here")
	}
	v := c.target(id, s.Define)
	return c.effect(s.Values[0], v.Type, func(c Ctx, t Term, ty Value) Term {
		if equal(c.level(), ty, noResult) {
			fail(s.Values[0].Pos(), "this has no result")
		}
		val := eval(c.Env, t)
		if v.Type == nil {
			v.Type, v.ID = ty, c.level()
			if x, ok := val.(VVar); ok && c.Locals[x.Level].Hidden { // a nicer name in messages
				c.Locals = append([]Local(nil), c.Locals...)
				c.Locals[x.Level].Name = id.Name
			}
		}
		return next(c.add(v, val))
	})
}

func (c Ctx) store(s *Store, next func(Ctx) Term) Term {
	c.mayWrite(s.Place)
	_, want := c.infer(s.Place)
	if g, _, _ := c.callee(s.Value); g != nil && throughMemory(s.Place) {
		fail(s.Value.Pos(), "this call could change where the result goes, so give it a line of its own first")
	}
	return c.effect(s.Value, want, func(c Ctx, t Term, _ Value) Term {
		return c.put(s.Place, t, next)
	})
}

// mayWrite makes sure that we own the memory that a place is in, if it is in any.
func (c Ctx) mayWrite(place Expr) {
	var x Expr
	switch p := place.(type) {
	case *Sel:
		x = p.X
	case *Deref:
		x = p.X
	default:
		return
	}
	t, ty := c.infer(x)
	if !isPointer(ty) {
		c.mayWrite(x)
	} else if c.Owner { // if not, reading it is refused already
		c.owned(x, eval(c.Env, t))
	}
}

// owned finds the memory that p points to, to write to it. p was written as x.
func (c Ctx) owned(x Expr, p Value) int {
	i := c.find(p)
	if i < 0 {
		c.notHeld(x.Pos(), p, "that "+c.show(p)+" may be written to here")
	}
	if c.Held[i].Read {
		fail(x.Pos(), "this func may only read %s. To write, it needs owns(%s) in its requires", c.show(p), c.show(p))
	}
	if len(c.Held[i].Readers) > 0 {
		c.race(x.Pos(), c.Held[i], "can't prove that "+c.show(p)+" may be written to here")
	}
	c.used(c.Held[i], true)
	return i
}

// throughMemory reports whether finding a place means reading memory first.
func throughMemory(place Expr) bool {
	for {
		switch x := place.(type) {
		case *Sel:
			place = x.X
			if _, ok := place.(*Ident); !ok {
				return true
			}
		case *Deref:
			place = x.X
			if _, ok := place.(*Ident); !ok {
				return true
			}
		default:
			return false
		}
	}
}

// put stores t in a place. To change a field, it makes a whole new struct, which
// then has to meet what its type requires.
func (c Ctx) put(place Expr, t Term, next func(Ctx) Term) Term {
	switch x := place.(type) {
	case *Ident:
		v := c.target(x, false)
		return TLet{[]Term{t}, next(c.add(v, eval(c.Env, t)))}
	case *Deref:
		p, _ := c.infer(x.X)
		return next(c.write(x.X, eval(c.Env, p), eval(c.Env, t)))
	case *Sel:
		s, ty := c.infer(x.X)
		p := eval(c.Env, s)
		pointer := isPointer(ty)
		if pointer {
			s, ty = c.load(x.X, p, ty)
		}
		data, ok := ty.(VData)
		if !ok || !data.D.Struct {
			fail(x.At, "only a field of a struct can be assigned to")
		}
		con := TCon{C: data.D.Cons[0], Params: quoteAll(c.level(), data.Args)}
		for _, n := range data.D.Names {
			f := t
			if n != x.Name {
				f, _ = c.structField(&Sel{At: x.At, Name: n}, s, data)
			}
			con.Args = append(con.Args, f)
		}
		for _, r := range data.D.requires(data.Args, eval(c.Env, con)) {
			c.mustProve(x.At, "what "+data.D.Name+" requires, after this assignment", r)
		}
		if pointer {
			return next(c.write(x.X, p, eval(c.Env, con)))
		}
		return c.put(x.X, con, next)
	}
	panic("put")
}

// write replaces what p points to. p was written as x.
func (c Ctx) write(x Expr, p, v Value) Ctx {
	i := c.owned(x, p)
	c.Held = append([]cell(nil), c.Held...)
	c.Held[i].Val = v
	return c
}

// ---- Loops

// ownerLoop is loop for a checked func. Memory that a round may change is
// forgotten too. A loop holds the same memory before every round, so there is no
// need to say so. It has to end only if it says decreases.
func (c Ctx) ownerLoop(s *For, after func(Ctx) Term) Term {
	top := c
	for _, id := range c.changes(s) {
		l := c.Locals[c.current(id)]
		top = top.add(l, top.fresh(l.Name))
	}
	if c.writes([]Stmt{s}) {
		top.Held = append([]cell(nil), top.Held...)
		for i, m := range top.Held {
			if !m.Read && len(m.Readers) == 0 { // a goroutine that reads it keeps it as it is
				top = top.hidden("("+top.show(m.Ptr)+" in the loop)", m.Type)
				top.Held[i].Val = top.Env[top.level()-1]
			}
		}
	}
	check := func(c Ctx, e Expr, want Value) Value {
		c.Spec = true
		return eval(c.Env, c.check(e, want))
	}
	for _, e := range s.Invariants {
		c.mustProve(e.Pos(), "that this invariant is true when the loop starts", check(c, e, vBool))
		top = top.learnValue(check(top, e, vBool))
	}
	cond := eval(top.Env, top.check(s.Cond, vBool))
	round := top.assume(cond, true)
	again := func(c2 Ctx) Term {
		for _, e := range s.Invariants {
			c2.mustProve(e.Pos(), "that a round of the loop keeps this invariant", check(c2, e, vBool))
		}
		if !sameRoutines(c2.Started, top.Started) {
			fail(s.At, "a goroutine that is started in a loop must be waited for in the same round, for now")
		}
		if len(c2.Deferred) != len(top.Deferred) {
			fail(s.At, "defer only runs when the whole func ends, so it can't be used in a loop here")
		}
		for _, m := range c2.Held {
			if hasMutex(m.Type) && !m.Read && !c2.among(top.Held, m) {
				c2.stillLocked(s.Body.End, m)
			}
		}
		for _, m := range top.Held {
			if i := c2.find(m.Ptr); i < 0 || c2.Held[i].Read != m.Read {
				c2.notHeld(s.At, m.Ptr, "that the next round of this loop still holds "+c2.show(m.Ptr))
			} else if now := c2.Held[i]; len(now.Readers) != len(m.Readers) {
				c2.race(s.At, now, "can't prove that the next round of this loop still owns "+c2.show(m.Ptr))
			}
		}
		if s.Decreases != nil {
			was, is := check(round, s.Decreases, vInt), check(c2, s.Decreases, vInt)
			c2.mustProve(s.Decreases.Pos(), "that this decreases every round", prim("<", is, was))
		}
		return done
	}
	in := round.inner()
	in.Continue = func(c2 Ctx) Term { return c2.leave(top).stmts(prefix(s.Post), again) }
	in.Break = func(c2 Ctx) Term { return after(c2.leave(top)) }
	in.stmts(s.Body.List, in.Continue)
	return after(top.assume(cond, false))
}

// writes reports whether statements may change memory.
func (c Ctx) writes(list []Stmt) bool {
	for _, s := range list {
		var found bool
		switch s := s.(type) {
		case *Store, *Do, *Go:
			found = true
		case *Assign:
			for _, v := range s.Values {
				g, _, _ := c.callee(v)
				found = found || g != nil
			}
		case *Block:
			found = c.writes(s.List)
		case *If:
			found = c.writes(prefix(s.Init)) || c.writes(s.Then.List) || c.writes(s.Else)
		case *For:
			found = c.writes(prefix(s.Init)) || c.writes(prefix(s.Post)) || c.writes(s.Body.List)
		case *Range:
			found = c.writes(s.Loop.Body.List)
		case *Switch:
			for _, k := range s.Cases {
				found = found || c.writes(k.Body.List)
			}
		}
		if found {
			return true
		}
	}
	return false
}
