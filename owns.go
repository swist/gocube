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
	"slices"
	"strings"
)

// Memory is the part of a Ctx that is about memory.
type Memory struct {
	Owner bool    // inside a checked func
	Later bool    // inside a func literal in one
	Spec  bool    // in a contract, which is erased
	Held  []cell  // what we hold: no two of these overlap, except to read
	Entry *[]cell // what was held when the function was called, for old

	// While giving or taking what a struct requires of memory:
	Under  Value // the case in which none of it is there, or nil
	Lend   bool  // it's only to read
	Parent int   // the ID of the struct
	Gone   []gone
	Twice  bool        // a receive split this in two cases, so the other one may look at a branch that this one never takes
	Shut   []token.Pos // the receives that found their channel closed
	Last   []Value     // the types of the results of the last call

	// For counts, see counts.go.
	Made  Value               // the channel that the last statement made
	Named bool                // a channel with a promise is fine here
	Ends  []Value             // inside a func literal: the receiving ends that others may have
	More  []Expr              // conditions that come later, for what they say is owed
	Ran   map[token.Pos]Value // whether a goroutine was started there

	// For goroutines, see routines.go.
	Started  []*routine        // those that a Wait will wait for
	Uses     map[int]bool      // the memory used so far, by ID: true if it was more than reading
	Again    bool              // the code was checked before
	Outside  []*routine        // inside a goroutine: those that the code around it could wait for
	Around   int               // where the Locals of the code right around this goroutine begin
	WaitsFor map[int]bool      // and the IDs of the WaitGroups that it waits for instead
	Handed   map[int]token.Pos // WaitGroups that a goroutine waits for, and where it was started
	Drains   *[]gone           // the channels that it goes through until they are closed

	// For what may wait for ever, see hangs.go.
	Moment   token.Pos   // when ended(x) is about: the start of this func, or of a round of a loop
	Watched  []Value     // what may end
	Thread   *thread     // who is running, or nil if nobody has to know
	Chans    []namedChan // the channels that are known by a name
	Duties   []Value     // the channels without a promise that this has to see drained
	Passed   []passed    // those that some func was called with
	Begun    []*routine  // the goroutines that were started
	Room     Value       // the capacity of the channel that was just made
	InStruct string      // looking at what this struct requires of memory
	Via      string      // which is sent on this channel
	Stores   bool        // or put away, for whoever finds it

	// For mutexes, see locks.go.
	InFunc bool              // inside a func that somebody may call while holding a lock
	Busy   map[int]token.Pos // memory that a func uses which the next call gets, by ID

	Shared   []share      // what we may lock. This is a fact, so it's never used up
	Deferred []gone       // what will be unlocked at the end
	Outer    map[int]bool // inside a goroutine: what the code around it held, by ID

	// For names that share memory, see views.go.
	Views []pointed

	// For interfaces, see interfaces.go.
	Lending bool     // a contract says who may use what goes into this one
	Gave    *[]given // what went into free interfaces since the last statement
	Unfree  []Value  // what is in these belongs to somebody, by a contract
	Looks   bool     // infer only looks at this, and doesn't keep it
	Locks   *[]gone  // inside a goroutine: what it locks

	Cluster // see settles.go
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
	Unless   Value       // if this is true, we don't have it after all. nil: we do
	Parent   int         // the ID of the struct whose requires gave us this
	Owned    bool        // that struct owns it, even if we may only read
	Kept     bool        // a duty to call a cancel func that the next round of a loop still has to have
	Back     bool        // a receiving end that goroutines had, and we waited for them
	Frozen   bool        // nobody ever writes to it again
	FrozenAt token.Pos   // since then, if that was in this func
	InField  bool        // and that was by a field that says frozen
	Volatile bool        // a call can write to it that doesn't say so, see steady in std/flag.cube
}

const whyVolatile = "calls such as flag.Parse can write to it, whoever has it. Copy it to a new variable after that, and use the copy"

// onlyTrusted refuses volatile(p) in all other places.
func onlyTrusted(d *Decl) {
	for i, es := range [][]Expr{d.Requires, d.Ensures} {
		for _, e := range es {
			visit(e, func(n any) {
				if call, ok := n.(*Call); ok && isIdent(call.Fn, "volatile") && (i == 0 || d.Kind != "trusted" || d.Pure) {
					fail(call.Pos(), "volatile only works in the ensures of a trusted func")
				}
			})
		}
	}
}

// isScalar reports whether a type is a number, a string or a bool.
func isScalar(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && (isNum(p) || p.Op == "string" || p.Op == "bool")
}

// gone says who took a pointer, for error messages.
type gone struct {
	ptr      Value
	who      string // or nobody, for a goroutine
	at       token.Pos
	unlocked bool
	closed   bool
	sent     bool
	read     bool  // for a deferred RUnlock
	chanType Value // for a deferred close
	// For any other deferred call: what it does, and where the defer was.
	body  []Stmt
	scope *Ctx
}

// checked reports whether g can change memory, or give another answer every time.
func (g *Global) checked() bool {
	d := g.Decl
	return d != nil && (d.Kind == "checked" || d.Kind == "trusted" && d.Sort == "func" && !d.Pure)
}

// results gives the types of the results that a call has, from its own type.
func results(ty Value) []Value {
	if p, ok := ty.(VPrim); ok {
		switch p.Op {
		case noResult.Op:
			return nil
		case "results":
			return p.Args
		}
	}
	return []Value{ty}
}

// noResult is the type of the result of a func that has none.
var noResult = VPrim{Op: "no result"}

// done stands for the rest of a checked func. There is no term for it, because
// the theory can't express it.
var done Term = TLit{true}

func isPointer(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && (p.Op == "*" || p.Op == fixedPtr)
}

// null is nil, as a value of the type ty.
func null(ty Value) Value {
	if p, ok := ty.(VPrim); ok && isPointer(p) {
		return prim("nil", p.Args[0])
	} else if isIface(ty) { // the same in all of them
		return prim("nil", vAny)
	} else if ok && isChan(p) { // the same in all directions
		return prim("nil", openChan(p))
	}
	return prim("nil", ty)
}

// ---- Declarations

// checked checks a checked func. c has its parameters.
func (ck *Checker) checked(d *Decl, c Ctx, doms []Term, kinds []kind) {
	for i, k := range kinds {
		if k != kindType {
			fail(d.TParams[i].Type.Pos(), "a checked func can only have ordinary types in [ ] for now")
		}
	}
	for _, n := range []string{"owns", "reads", "calls", "keeps", "sends", "receives", "shared", "frozen", "volatile", "old", "owed", "coming", "drained", "arrives", "ends", "ended", "whenIs"} {
		if ck.Globals[n] != nil {
			fail(d.At, "%s is declared in this package, so contracts can't use its usual meaning", n)
		}
	}
	for _, p := range d.Params {
		if k := keepsOf(d, p.Name); k != nil && d.Body != nil {
			fail(k.Pos(), "keeps is only for trusted funcs for now")
		}
	}
	names := resultNames(d)
	for _, n := range names {
		if len(d.Ensures) > 0 && c.lookup(n) >= 0 {
			fail(d.Ensures[0].Pos(), "a parameter is called %s, so ensures can't tell them apart", n)
		}
	}
	typ := c.resultType(d)
	want := eval(c.Env, typ)
	types := results(want)
	all := append(append([]Param(nil), d.TParams...), d.Params...)
	for i := len(all) - 1; i >= 0; i-- {
		typ = TPi{all[i].Name, doms[i], typ}
	}
	// A checked func can call itself: it promises nothing if it never returns.
	ck.Globals[d.Name] = &Global{Type: eval(nil, typ), Arity: len(all), Kinds: kinds, Decl: d}

	ck.Bodies = append(ck.Bodies, func() {
		fuel = 100000
		c.Facts = ck.Axioms
		ck.bodyOf(d, c, names, want, types)
		if d.Settles != nil {
			ck.settles(d, c, names, want, types)
		}
	})
}

// resultType is the type of what d gives: one value, several, or none.
func (c Ctx) resultType(d *Decl) Term {
	var outs []Term
	for _, r := range d.Results {
		t, _ := c.typ(r.Type)
		outs = append(outs, t)
	}
	switch len(outs) {
	case 0:
		return TPrim{Op: noResult.Op}
	case 1:
		return outs[0]
	}
	return TPrim{Op: "results", Args: outs}
}

// bodyOf checks the body of a checked func, and that its contract makes sense.
func (ck *Checker) bodyOf(d *Decl, c Ctx, names []string, want Value, types []Value) {
	ck.classicGo(d)
	ck.findBoxes(d)
	ck.In, ck.Copied = d.At, 0
	c.Locals = append([]Local(nil), c.Locals...)
	for i := range c.Locals {
		if lends(c.Locals[i].Type) {
			c.Locals[i].Borrow = borrowed(d, c.Locals[i].Name)
			c.Locals[i].Entry = c.Env[i]
		}
	}
	for i, l := range c.Locals {
		if isFunc(l.Type) {
			c.Locals[i].Impure = callsOf(d, l.Name) != nil || saysOwns(d.Requires, l.Name)
		}
	}
	params, vals := c.Locals, c.Env
	for i, l := range c.Locals {
		// Whoever knows that owed(ch) == n counts on it that nobody else receives any.
		if receivable(l.Type) && countsFor(d.Requires, l.Name) && !claimsEnd(d.Requires, l.Name) {
			c.Ends = append(c.Ends[:len(c.Ends):len(c.Ends)], end(c.Env[i]))
		}
		if r := inRange(l.Type, c.Env[i]); r != nil {
			c = c.assume(r, true)
		}
	}
	c.Owner = true
	c.Gave = c.newList()
	c.More = d.Ensures
	c.Held = ck.Frozen
	for i, l := range params {
		if isFunc(l.Type) && callsOf(d, l.Name) != nil {
			c = c.hold(cell{Ptr: vals[i], Val: VLit{true}, Type: funcLent})
		}
	}
	c.Shared = append(c.Shared[:len(c.Shared):len(c.Shared)], c.Everybody...)
	c = c.starts(d)
	if d.Before != nil {
		c = d.Before(c)
	}
	if c.World != nil {
		c = c.begin()
	}
	c = c.give(d.Requires, "")
	c.More = nil
	entry := c.Held
	c.Entry = &entry

	// The ensures has to make sense by itself, for callers who see nothing else.
	post := c
	post.Held = readable(c.Held)
	for i, n := range names {
		post = post.bind(n, types[i])
	}
	post.give(d.Ensures, "")
	log := ck.newLog(d)
	if d.Body == nil {
		log.believed(d, names, func(i int) bool { return c.mayEnd(types[i]) || saysEnds(d.Ensures, names[i]) })
		return
	}
	for _, e := range d.Ensures {
		visit(e, func(n any) {
			if id, ok := n.(*Ident); ok && id.Name == "arrives" {
				fail(id.At, "arrives is for trusted funcs. For a checked func, this is worked out from its body")
			}
		})
	}
	log.params = slices.Repeat([]int{-1}, len(c.Chans)) // those in fields, which give found
	for i, l := range params {
		if c.hasName(l.Type) {
			c.Chans = append(c.Chans, namedChan{vals[i], fmt.Sprint("param ", i)})
			log.show[fmt.Sprint("param ", i)] = l.Name
			log.params = append(log.params, i)
			log.ends[fmt.Sprint("param ", i)] = !isChan(l.Type)
		}
	}
	log.main = c.begins(shortName(d.Name), "", log)
	c.Thread = log.main
	defer func() { log.main.finish(nil) }()

	c = c.watches(d.Ensures)
	c.Assigned = map[string]bool{} // once more, because now it's known what calls write to
	c.note(d.Body.List, append(d.Params[:len(d.Params):len(d.Params)], d.Results...))
	var vars [][2]int // the results that are variables: which one, and its ID
	for i, r := range d.Results {
		if r.Name == "_" {
			continue
		}
		z := c.zero(types[i])
		if z == nil {
			fail(r.Type.Pos(), "a result with a name starts as zero, and that isn't allowed or not known here")
		}
		vars = append(vars, [2]int{i, c.level()})
		c = c.add(Local{Name: r.Name, Type: types[i], ID: c.level(), At: r.Type.Pos(), Result: true}, z)
	}

	c.body(d.Body, want, func(c Ctx, e Expr) Term {
		at := d.Body.End
		if e != nil {
			at = e.Pos()
		}
		if e == nil && len(vars) > 0 {
			var list []Expr
			for _, r := range d.Results {
				list = append(list, &Ident{At: at, Name: r.Name})
			}
			if e = list[0]; len(list) > 1 {
				e = &Tuple{list}
			}
		}
		if e == nil && len(types) > 0 {
			fail(at, "a return without a value, or the end, can be reached here, but %s has a result", d.Name)
		}
		if e != nil && len(types) == 0 {
			fail(at, "%s has no result, so it can't return one", d.Name)
		}
		finish := func(c Ctx, out []Value) Term {
			// The parameters in it are the ones the caller passed in. Only the
			// elements of slices that it owns can be different.
			after := append(Env(nil), vals...)
			for i, p := range params {
				if p.Borrow == "owns" {
					after[i] = c.Env[c.current(p.ID)]
				}
			}
			f := c.frame(params, after)
			for i, v := range out {
				f = f.add(Local{Name: names[i], Type: types[i], ID: f.level()}, v)
			}
			c.arrived(at, out)
			c.settled(at, nil)
			c.returned(at, d, names, types, out)
			f.Held, f.Gone, f.Facts = c.Held, c.Gone, c.Facts
			f = f.take(d.Ensures, at, "what is ensured here", d.Name, readable(c.Held))
			for _, m := range f.Held {
				if m.mustUnlock() {
					f.stillLocked(at, m)
				}
			}
			for i, v := range out {
				if c.hasName(types[i]) && !isNilChan(v) && !(c.mayEnd(types[i]) && c.surelyEnds(v)) {
					log.same = append(log.same, [2]string{c.nameOf(v), fmt.Sprint("result ", i)})
				}
			}
			c.Held = f.Held
			for i, v := range out {
				c.mayHave(at, v, types[i])
			}
			for _, m := range entry {
				if equal(c.level(), m.Type, funcLent) && c.find(m.Ptr) < 0 {
					fail(at, "the caller only lent %s until this func returns, and a goroutine may still call it", c.show(m.Ptr))
				}
			}
			c.ended(at, out)
			return done
		}
		returns := func(c Ctx, out []Value) Term {
			if len(vars) == 0 {
				return c.runDeferred(at, func(c Ctx) Term { return finish(c, out) })
			}
			for _, v := range vars { // what is deferred can still change these
				c = c.add(c.Locals[v[1]], out[v[0]])
			}
			return c.runDeferred(at, func(c Ctx) Term {
				out := slices.Clone(out)
				for _, v := range vars {
					out[v[0]] = c.Env[c.current(v[1])]
				}
				return finish(c, out)
			})
		}
		if e == nil {
			return returns(c, nil)
		}
		for i, n := range names {
			c.Named = c.Named || isFunc(types[i]) && saysOwns(d.Ensures, n)
		}
		return c.values(e, types, func(c Ctx, out []Value) Term {
			c.Named = false
			return returns(c, out)
		})
	})
}

// values works out the results of a return: one, several, or those of a call.
func (c Ctx) values(e Expr, types []Value, then func(Ctx, []Value) Term) Term {
	if g, _, _ := c.callee(e); g != nil || c.localCall(e) != nil || c.isValueCall(e) {
		return c.effects(e, types, then)
	}
	list := []Expr{e}
	if t, ok := e.(*Tuple); ok {
		list = t.List
	}
	if len(list) != len(types) {
		fail(e.Pos(), "%s needed here, not %d", plural(len(types), "result"), len(list))
	}
	var from func(c Ctx, i int, out []Value) Term
	from = func(c Ctx, i int, out []Value) Term {
		if i == len(list) {
			return then(c, out)
		}
		return c.effect(c.named(list[i]), types[i], func(c Ctx, t Term, _ Value) Term {
			return from(c, i+1, append(out[:i:i], eval(c.Env, t)))
		})
	}
	return from(c, 0, nil)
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
	if c.Copied += len(c.Locals); c.Copied > 5_000_000 {
		fail(c.In, "there are too many cases to go through here. Move a part of this func into one of its own")
	}
	c.Locals = append([]Local(nil), c.Locals...)
	for i := range c.Locals {
		c.Locals[i].Hidden = true
	}
	for i, l := range params {
		c = c.add(Local{Name: l.Name, Type: l.Type, ID: c.level(), Kind: l.Kind, Entry: l.Entry}, vals[i])
	}
	c.Spec, c.Literal, c.Assigned, c.InStruct = true, 0, map[string]bool{}, ""
	return c
}

// unframe goes back to the variables of outer.
func (c Ctx) unframe(outer Ctx) Ctx {
	c.Locals = append(append([]Local(nil), outer.Locals...), c.Locals[outer.level():]...)
	for i := outer.level(); i < len(c.Locals); i++ {
		c.Locals[i].Hidden = true
	}
	c.Spec, c.Literal, c.Assigned, c.Entry = outer.Spec, outer.Literal, outer.Assigned, outer.Entry
	c.InStruct, c.Via, c.Stores = outer.InStruct, outer.Via, outer.Stores
	return c
}

// ---- Contracts

// conjuncts splits a && b && c. Ownership has to be one of those. It can depend on
// something, as in err != nil || owns(p), but not the other way around.
func conjuncts(es []Expr) (out []Expr) {
	for _, e := range es {
		if b, ok := e.(*Binary); ok && b.Op == token.LAND {
			out = append(out, conjuncts([]Expr{b.L, b.R})...)
		} else if ok && b.Op == token.LOR && owning([]Expr{b.R}) { // a || b && c is a || b, and a || c
			for _, r := range conjuncts([]Expr{b.R}) {
				out = append(out, &Binary{b.At, b.Op, b.L, r})
			}
		} else {
			out = append(out, e)
		}
	}
	return out
}

// owning reports whether any of these conditions says who has some memory.
func owning(es []Expr) bool {
	found := false
	for _, e := range es {
		visit(e, func(n any) {
			call, ok := n.(*Call)
			if !ok {
				return
			}
			id, ok := call.Fn.(*Ident)
			found = found || ok && (id.Name == "owns" || id.Name == "reads" || id.Name == "sends" || id.Name == "receives" || id.Name == "shared" || id.Name == "frozen" || id.Name == "volatile")
		})
	}
	return found
}

// claim is owns(p), reads(p), sends(p) or shared(p), or b || owns(p). It's what a contract
// can say about who has what.
type claim struct {
	kind   string // owns, reads or shared, slice if it's about a slice, or empty
	x      Expr
	ptr    Value
	elem   Value
	null   Value
	unless Value // the b, or nil
}

func either(a, b Value) Value {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	return choose(a, func() Value { return VLit{true} }, func() Value { return b })
}

func (c Ctx) claim(e Expr) claim {
	if b, ok := e.(*Binary); ok && b.Op == token.LOR && owning([]Expr{b.R}) && !owning([]Expr{b.L}) {
		in := c
		if c.Under != nil {
			in = c.assume(c.Under, false)
		}
		l := eval(c.Env, in.check(b.L, vBool))
		k := c.assume(l, false).claim(b.R)
		if k.kind != "" {
			k.unless = either(l, k.unless)
		}
		return k
	}
	call, ok := e.(*Call)
	if !ok || call.Bracket {
		return claim{}
	}
	id, ok := call.Fn.(*Ident)
	if ok && id.Name == "keeps" && c.lookup("keeps") < 0 {
		if len(call.Args) != 2 || asLit(call.Args[1]) == nil {
			fail(id.At, "keeps needs a func, and one that says what its arguments are like, as in keeps(f, func(n int) bool { return 0 <= n })")
		}
		return claim{kind: "slice"}
	}
	if ok && id.Name == "calls" && c.lookup("calls") < 0 {
		if len(call.Args) == 0 {
			fail(id.At, "calls needs a func, as in calls(f)")
		}
		if _, ty := c.peek(call.Args[0]); !isFunc(ty) {
			fail(call.Args[0].Pos(), "calls needs a func, but this has type %s", c.show(ty))
		}
		return claim{kind: "slice"} // see runArgs
	}
	if !ok || id.Name != "owns" && id.Name != "reads" && id.Name != "frozen" && id.Name != "sends" && id.Name != "receives" && id.Name != "shared" && id.Name != "volatile" || c.lookup(id.Name) >= 0 {
		return claim{}
	}
	if len(call.Args) != 1 {
		fail(id.At, "%s needs one argument, as in %s(p)", id.Name, id.Name)
	}
	if c.Under != nil {
		c = c.assume(c.Under, false)
	}
	x := call.Args[0]
	r, isEnd := x.(*Recv)
	if isEnd && id.Name == "owns" {
		x = r.X
	}
	t, ty := c.infer(x)
	if isEnd && id.Name == "owns" || id.Name == "receives" {
		if !receivable(ty) {
			fail(x.Pos(), "%s is about receiving, and this has type %s", id.Name, c.show(ty))
		}
		elem := comingFrom(ty)
		return claim{kind: map[string]string{"owns": "owns", "receives": "reads"}[id.Name], x: x, ptr: end(eval(c.Env, t)), elem: elem, null: prim("nil", elem)}
	}
	if lends(ty) && id.Name != "shared" {
		if x, ok := call.Args[0].(*Ident); !ok || c.lookup(x.Name) < 0 {
			fail(call.Args[0].Pos(), "%s of a slice or a map only works for a parameter for now", id.Name)
		}
		return claim{kind: "slice"}
	}
	if isChan(ty) && (id.Name == "owns" || id.Name == "sends") {
		if ty.(VPrim).Op == "<-chan" {
			fail(call.Args[0].Pos(), "%s is about sending, and this is a %s. Receiving only needs a right if it matters how many come: owns(<-ch), or receives(ch)", id.Name, c.show(ty))
		}
		return claim{kind: map[string]string{"owns": "owns", "sends": "reads"}[id.Name], x: call.Args[0], ptr: eval(c.Env, t), elem: openChan(ty), null: null(ty)}
	}
	if id.Name == "owns" && c.mayEnd(ty) {
		return claim{kind: "owns", x: call.Args[0], ptr: eval(c.Env, t), elem: duty, null: null(ty)}
	}
	if isFunc(ty) && id.Name == "owns" {
		return claim{kind: "owns", x: x, ptr: eval(c.Env, t), elem: funcState, null: nilFunc(ty)}
	}
	if id.Name == "sends" {
		fail(call.Args[0].Pos(), "sends needs a channel, but this has type %s", c.show(ty))
	}
	if isChan(ty) && id.Name == "reads" {
		fail(id.At, "for sending, use sends. For receiving, use receives, if it matters how many come")
	}
	if isFixed(ty) {
		if id.Name == "owns" {
			fail(call.Args[0].Pos(), "nobody can own this, because it's from a field that says frozen(...)")
		}
		return claim{kind: "slice"}
	}
	if isIface(ty) {
		return c.claimIface(id, call.Args[0], eval(c.Env, t), ty)
	}
	if !isPointer(ty) {
		fail(call.Args[0].Pos(), "%s needs a pointer, but this has type %s", id.Name, c.show(ty))
	}
	elem := ty.(VPrim).Args[0]
	if id.Name == "shared" && !hasMutex(elem) {
		fail(call.Args[0].Pos(), "shared needs a pointer to a struct with a sync.Mutex, but this has type %s", c.show(ty))
	}
	if c.forEverybody(elem) {
		if id.Name == "owns" {
			fail(call.Args[0].Pos(), "%s can be used by several goroutines at once, so nobody owns it", c.show(eval(c.Env, t)))
		}
		return claim{kind: "slice"}
	}
	if id.Name == "volatile" && !isScalar(elem) {
		fail(call.Args[0].Pos(), "volatile only works for a pointer to a number, a string or a bool, and this has type %s", c.show(ty))
	}
	return claim{kind: id.Name, x: call.Args[0], ptr: eval(c.Env, t), elem: elem, null: null(ty)}
}

// give assumes a contract. What it owns is added to what is held. from says
// where it comes from, and is empty for the contract of the func being checked.
func (c Ctx) give(es []Expr, from string) Ctx { return c.giveSome(es, from, nil) }

// giveSome is give, without the conditions that skip says.
func (c Ctx) giveSome(es []Expr, from string, skip func(int) bool) Ctx {
	spec := c.Spec
	c.Spec = true
	for i, e := range conjuncts(es) {
		k := c.claim(e)
		if k.kind == "slice" {
			continue
		}
		if k.kind == "" {
			if skip != nil && skip(i) {
				continue
			}
			in := c
			if c.Under != nil {
				in = c.assume(c.Under, false)
			}
			c = c.learnValue(either(c.Under, eval(c.Env, in.check(e, vBool))))
			continue
		}
		unless := either(c.Under, k.unless)
		if k.kind == "shared" {
			c = c.share(k.ptr, k.elem, unless)
			c = c.assume(either(unless, negate(prim("same", k.ptr, k.null))), true)
			continue
		}
		if k.kind == "volatile" {
			c = c.hold(cell{Ptr: k.ptr, Val: prim("volatile", k.ptr, VLit{int64(0)}), Type: k.elem, Read: true, Volatile: true, Unless: unless})
			c = c.assume(either(unless, negate(prim("same", k.ptr, k.null))), true)
			continue
		}
		if k.kind == "frozen" {
			c = c.hold(cell{Ptr: k.ptr, Val: frozenValue(k.ptr), Type: k.elem, Read: true, Frozen: true, Unless: unless})
			c = c.assume(either(unless, negate(prim("same", k.ptr, k.null))), true)
			if r := inRange(k.elem, frozenValue(k.ptr)); r != nil {
				c = c.assume(either(unless, r), true)
			}
			continue
		}
		if equal(c.level(), k.elem, inside) {
			c.Unfree = append(c.Unfree[:len(c.Unfree):len(c.Unfree)], k.ptr)
		}
		read := k.kind == "reads" || c.Lend
		if read && c.Entry != nil && !c.Lend {
			if isOpen(k.elem) {
				fail(e.Pos(), "write requires sends(...) and leave it out of ensures: the right to send goes back by itself")
			}
			if isComing(k.elem) {
				fail(e.Pos(), "write requires receives(...) and leave it out of ensures: the right to receive goes back by itself")
			}
			fail(e.Pos(), "write requires reads(...) and leave it out of ensures: what is only read goes back by itself")
		}
		for _, m := range c.Held {
			if equal(c.level(), m.Ptr, k.ptr) && !(read && m.Read) {
				fail(e.Pos(), "%s is already held here, and it can't be held twice", c.show(k.ptr))
			}
		}
		// We don't know what is there, only its type.
		name := c.show(k.ptr)
		if id, ok := k.x.(*Ident); ok && from != "" && id.Name == "result" {
			name = "(" + name + ")"
		} else if from != "" {
			name = "(" + name + " after " + from + ")"
		} else if id, ok := k.x.(*Ident); ok && c.Parent == 0 {
			name = id.Name
		}
		var val Value = uncounted
		if counts := isComing(k.elem); counts || isOpen(k.elem) {
			if counts || saysOwed(append(es[:len(es):len(es)], c.More...), k.x) {
				name = c.countName(cell{Ptr: k.ptr, Type: k.elem})
				if from != "" {
					name = "(" + name + " after " + from + ")"
				}
				c = c.hidden(name, vInt)
				val = c.Env[c.level()-1]
			}
		} else {
			c = c.hidden(name, k.elem)
			val = c.Env[c.level()-1]
		}
		if id, ok := k.x.(*Ident); ok && c.InStruct != "" && isOpen(k.elem) {
			c = c.nameChan(k.ptr, "in "+c.InStruct+"."+id.Name)
		}
		c = c.hold(cell{Ptr: k.ptr, Val: val, Type: k.elem, Read: read, Unless: unless, Parent: c.Parent, Owned: k.kind == "owns"})
		if !isComing(k.elem) {
			c = c.assume(either(unless, negate(prim("same", k.ptr, k.null))), true)
		}
		c = c.open(c.Held[len(c.Held)-1], from, nil)
	}
	c.Spec = spec
	return c
}

// open gives what the struct in m requires of the memory that it points to. So
// owns(l) is about all of what belongs to l.
func (c Ctx) open(m cell, from string, skip func(int) bool) Ctx {
	d, ok := m.Type.(VData)
	if !ok || len(d.D.Guards) == 0 {
		return c
	}
	f := c.fieldsOf(d, m.Val)
	f.Under, f.Lend, f.Parent = m.Unless, m.Read, m.ID
	f = f.giveSome(d.D.Guards, from, skip)
	f.Under, f.Lend, f.Parent = c.Under, c.Lend, c.Parent
	return f.unframe(c)
}

// fieldsOf is a frame where the variables are the fields of the struct v.
func (c Ctx) fieldsOf(d VData, v Value) Ctx {
	var fields []Local
	var vals []Value
	for i, n := range d.D.Names {
		fields = append(fields, Local{Name: n, Type: eval(d.Args, d.D.Cons[0].Fields[i])})
		vals = append(vals, structField(d.D, d.Args, i, v))
	}
	c = c.frame(fields, vals)
	c.InStruct = d.D.Name
	return c
}

// learnValue assumes v. If v says that something in memory equals some x, then x
// takes its place there: that says the same, and is easier to compute with.
func (c Ctx) learnValue(v Value) Ctx {
	place := len(c.Facts) // of what v says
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
			for k, x := range eq.Args[:2] {
				if mentionsElement(eq.Args[1-k]) {
					continue // that isn't easier
				}
				if with, ok := c.replaceUnknown(m.Val, x, eq.Args[1-k]); ok {
					c.Held[i].Val = with
					// Say the same about it everywhere, but keep the equation.
					facts := append([]Fact(nil), c.Facts...)
					for j := len(c.Axioms); j < place; j++ {
						facts[j].V = exchange(c.level(), facts[j].V, x, eq.Args[1-k])
					}
					c.Facts = facts
					if b, ok := eq.Args[1-k].(VPrim); ok && b.Op == "build" { // it's still a length
						c = c.assume(prim("<=", VLit{int64(0)}, prim("len", b)), true)
					}
					return
				}
			}
		}
	}
	visit(v)
	return c
}

// sharpen looks at what is known once more, after c learned something new. If it
// knew a || b, and a is false now, then b may say what something in memory is.
func (c Ctx) sharpen() Ctx {
	if !c.Owner {
		return c
	}
	for i := len(c.Axioms); i < len(c.Facts); i++ {
		or, ok := c.Facts[i].V.(VIf)
		if !ok || !c.Facts[i].Is {
			continue
		}
		if t, ok := or.Then.(VLit); !ok || t.V != true || !mentionsSame(or.Else) || !c.proves(negate(or.Cond)) {
			continue
		}
		c.Facts = append(append([]Fact(nil), c.Facts[:i]...), c.Facts[i+1:]...)
		c = c.learnValue(or.Else)
		i--
	}
	return c
}

// mentionsElement reports whether v depends on some element of an unknown slice.
func mentionsElement(v Value) bool {
	switch v := v.(type) {
	case VPrim:
		return v.Op == "at" || slices.ContainsFunc(v.Args, mentionsElement)
	case VElim:
		return mentionsElement(v.X)
	case VCon:
		return slices.ContainsFunc(v.Args, mentionsElement)
	}
	return false
}

// mentionsSame reports whether v is about two things being equal, perhaps among
// others.
func mentionsSame(v Value) bool {
	switch v := v.(type) {
	case VPrim:
		return v.Op == "same" || v.Op == "=="
	case VIf:
		return mentionsSame(v.Cond) || mentionsSame(v.Then) || mentionsSame(v.Else)
	}
	return false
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
	c.Locals[c.level()-1].Impure = isFunc(ty)
	return c
}

// hold adds memory. It doesn't overlap with what we have already, unless both are
// only for reading.
//
// Inside a goroutine, what the code around it holds is another matter. It may have been
// given away since, and then m can be just that. Only what the goroutine has used is
// surely its own.
func (c Ctx) hold(m cell) Ctx {
	for _, o := range c.Held {
		if _, used := c.Uses[o.ID]; c.Outer[o.ID] && !used {
			continue
		}
		if (!o.Read || !m.Read || siblings(o, m)) && equal(c.level(), o.Type, m.Type) {
			c = c.assume(either(either(o.Unless, m.Unless), negate(prim("same", m.Ptr, o.Ptr))), true)
		}
	}
	if m.ID == 0 {
		c.Cells++
		m.ID = c.Cells
	}
	if d, ok := m.Type.(VData); ok {
		for _, i := range d.D.Steady {
			at := func(v Value) Value { return structField(d.D, d.Args, i, v) }
			c = c.assume(either(m.Unless, sameKey(eval(d.Args, d.D.Cons[0].Fields[i]), at(m.Val), at(frozenValue(m.Ptr)))), true)
		}
	}
	n := len(c.Held)
	c.Held = append(c.Held[:n:n], m)
	return c
}

// siblings reports whether o and m belong to the same struct. What a struct owns is
// never the same memory twice, also for those who may only read it.
func siblings(o, m cell) bool {
	return o.Parent != 0 && o.Parent == m.Parent && o.Owned && m.Owned
}

// take proves a contract, and removes what it owns from what is held. The
// contract itself only sees that, and what is in seen.
func (c Ctx) take(es []Expr, at token.Pos, what, who string, seen []cell) Ctx {
	c = c.settleGiven()
	c.Held = append([]cell(nil), c.Held...)
	c, _ = c.takeSome(es, at, what, who, seen, nil)
	for i := range c.Held {
		if m := c.Held[i]; m.Lent && m.counts() {
			c = c.recount(i, " after "+who)
		}
		c.Held[i].Lent = false // it comes back at the end of the call
	}
	return c
}

// takeSome does the work for take. It also returns what the contract saw. If a
// condition can't be proved, failed may take care of that.
func (c Ctx) takeSome(es []Expr, at token.Pos, what, who string, seen []cell, failed func(int)) (Ctx, []cell) {
	in := c // in.Held is what the contract can see
	in.Held, in.Spec = seen, true
	rest := c.Held
	var lent []cell // what a struct owns, if this only lends it
	for n, e := range conjuncts(es) {
		k := in.claim(e)
		if k.kind == "slice" {
			continue
		}
		if k.kind == "" {
			v := eval(in.Env, in.check(e, vBool))
			if failed != nil && !in.proves(v) {
				failed(n)
				continue
			}
			in.mustProve(at, what, v)
			in = in.assume(v, true)
			continue
		}
		if k.unless != nil && in.proves(k.unless) {
			continue
		}
		if equal(c.level(), k.elem, inside) {
			old := c
			old.Held = rest
			rest = old.putBack(k.ptr)
		}
		if old := c; k.kind != "shared" {
			old.Held = rest
			rest = old.uncover(k.ptr).Held
		}
		from := in // what is asked for is only needed if unless is false
		from.Held, from.Gone = rest, c.Gone
		if k.unless != nil {
			from = from.assume(k.unless, false)
		}
		if k.kind == "shared" {
			from.mayLock(at, k.ptr, k.elem, what, who)
			continue
		}
		if k.kind == "frozen" { // if it's ours, that ends here
			if from.proves(VLit{false}) {
				continue // never here
			}
			if from.proves(prim("same", k.ptr, k.null)) {
				fail(at, "can't prove %s: frozen(%s)\n    this pointer is nil here", what, c.show(k.ptr))
			}
			f := from.freeze(at, k.ptr, k.elem, "something that nobody ever writes to again")
			rest = f.Held
			i := f.find(k.ptr)
			in.Held = append(in.Held[:len(in.Held):len(in.Held)], rest[i])
			continue
		}
		kind := k.kind
		if c.Lend {
			kind = "reads"
		}
		text := what + ": " + c.right(k.ptr, k.elem, kind == "reads")
		i := from.find(k.ptr)
		if i < 0 && in.find(k.ptr) >= len(seen) {
			fail(at, "can't prove %s\n    the same call already uses %s, and what is owned can't be used twice", text, c.show(k.ptr))
		}
		if i < 0 {
			err := try(func() {
				if isDuty(k.elem) {
					from.noDuty(at, k.ptr, text)
				}
				if isOpen(k.elem) {
					from.noRight(at, k.ptr, text)
				}
				if isComing(k.elem) {
					from.noEnd(at, k.ptr, text)
				}
				from.notHeld(at, k.ptr, text)
			})
			if k.unless != nil {
				in.splitOr(k.unless, err)
			}
			from.whichOne(k.ptr, k.elem, err)
		}
		from.isThere(at, rest[i], text)
		m := rest[i]
		if m.Volatile {
			fail(at, "can't prove %s\n    %s", text, whyVolatile)
		}
		if equal(c.level(), m.Type, funcLent) {
			fail(at, "can't prove %s\n    the caller only lent this func, because the contract says calls(...), so it can't be kept", text)
		}
		if m.counts() && m.Lent {
			fail(at, "can't prove %s\n    the same call already uses %s, and then its count can't be right", text, c.show(k.ptr))
		}
		if m.counts() && isOpen(k.elem) && kind != "reads" && !saysOwed(es, k.x) {
			fail(at, "can't prove %s\n    %s has a promise to keep, and this contract doesn't say how much of it is left. Add owed(...) == ... to it", text, c.show(k.ptr))
		}
		if kind == "reads" {
			rest = append([]cell(nil), rest...)
			rest[i].Lent = true
			if k.kind == "owns" {
				for _, o := range lent {
					if equal(c.level(), o.Type, m.Type) {
						in.mustProve(at, what+", because it can't own the same memory twice", either(either(o.Unless, k.unless), negate(prim("same", m.Ptr, o.Ptr))))
					}
				}
				lent = append(lent, cell{Ptr: m.Ptr, Type: m.Type, Unless: k.unless})
			}
			m.Read = true
		} else {
			if m.Read && isOpen(k.elem) {
				fail(at, "can't prove %s\n    this func may only send on it, because its requires says sends and not owns", text)
			}
			if m.Read && isComing(k.elem) {
				fail(at, "can't prove %s\n    others may receive too, because the requires of this func says receives(...) and not owns(<-...)", text)
			}
			if m.Frozen {
				fail(at, "can't prove %s\n    %s", text, c.whyFrozen(m))
			}
			if m.Read {
				fail(at, "can't prove %s\n    this func may only read it, because its requires says reads and not owns", text)
			}
			if len(m.Readers) > 0 {
				c.race(at, m, "can't prove "+text)
			}
			if m.Lent {
				fail(at, "can't prove %s\n    the same call also reads it, and nobody else may use what is owned", text)
			}
			if id, ok := k.x.(*Ident); ok && isOpen(k.elem) {
				c.movesInto(at, k.ptr, id.Name)
			}
			rest = append(append([]cell(nil), rest[:i]...), rest[i+1:]...)
			c.Gone = append(c.Gone[:len(c.Gone):len(c.Gone)], gone{ptr: k.ptr, who: who, at: at})
		}
		c.used(m, kind == "owns")
		m.Unless = k.unless
		in.Held = append(in.Held[:len(in.Held):len(in.Held)], m)

		// And all that belongs to it.
		if d, ok := m.Type.(VData); ok && len(d.D.Guards) > 0 && !m.Frozen {
			from.Held, from.Gone, from.Lend = rest, c.Gone, kind == "reads"
			f, more := from.fieldsOf(d, m.Val).takeSome(d.D.Guards, at, what+", as "+d.D.Name+" requires", who, nil, nil)
			rest, c.Gone = f.Held, f.Gone
			in.Held = append(in.Held, more...)
		}
	}
	c.Held = rest
	return c, in.Held
}

// isThere makes sure that we have m, if that depends on something.
func (c Ctx) isThere(at token.Pos, m cell, what string) {
	if m.Unless == nil || c.proves(negate(m.Unless)) {
		return
	}
	c.splitOr(m.Unless, &Error{at, fmt.Sprintf("can't prove %s\n    it's only there if this is false:  %s", what, c.show(m.Unless))})
}

// whichOne is for a pointer that we can't find. If it must be one of those that we
// have, then a proof can look at them one at a time.
func (c Ctx) whichOne(ptr, elem Value, err *Error) {
	var any, first Value
	for _, m := range c.Held {
		if !equal(c.level(), m.Type, elem) {
			continue
		}
		same := prim("same", ptr, m.Ptr)
		if c.proves(negate(same)) {
			continue
		}
		if any = either(any, same); first == nil {
			first = same
		}
	}
	if any != nil && c.proves(any) {
		panic(&split{first, err})
	}
	panic(err)
}

// close is the opposite of open, for the struct at place i.
func (c Ctx) close(i int, at token.Pos, what, who string, failed func(int)) Ctx {
	m := c.Held[i]
	d, ok := m.Type.(VData)
	if !ok || len(d.D.Guards) == 0 {
		return c
	}
	f := c.fieldsOf(d, m.Val)
	f, _ = f.takeSome(d.D.Guards, at, what, who, nil, failed)
	c.Held, c.Gone = f.Held, f.Gone
	return c
}

// withoutParts forgets the memory that belongs to a struct which is given back.
func (c Ctx) withoutParts(id int) Ctx {
	var held []cell
	var parts []int
	for _, m := range c.Held {
		if m.Parent == id {
			parts = append(parts, m.ID)
		} else {
			held = append(held, m)
		}
	}
	c.Held = held
	for _, p := range parts {
		c = c.withoutParts(p)
	}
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
	if n := int(at); c.File == nil || n < c.File.Base() || n > c.File.Base()+c.File.Size() {
		return ""
	}
	return fmt.Sprintf(" on line %d", c.File.Position(at).Line)
}

func (c Ctx) notHeld(at token.Pos, ptr Value, what string) {
	if p, ok := ptr.(VPrim); ok && p.Op == "nil" {
		fail(at, "can't prove %s\n    this pointer is nil here%s", what, c.fromShut())
	}
	var held []string
	for _, m := range c.Held {
		held = append(held, c.right(m.Ptr, m.Type, m.Read))
	}
	if held == nil {
		held = []string{"nothing. If the caller has it, say so: requires reads(" + c.show(ptr) + "), or preserves owns(" + c.show(ptr) + ")"}
	}
	why, race := "", false
	for _, g := range c.Gone {
		if !equal(c.level(), g.ptr, ptr) && !c.proves(prim("same", g.ptr, ptr)) {
			continue
		}
		race = g.who == ""
		if g.sent {
			why = "\n    " + c.show(ptr) + " was sent away" + c.onLine(g.at) + ", so whoever receives it may be using it"
		} else if g.unlocked {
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
	if isFixed(ty) { // it never changes, so anybody may look
		return c.quote(c.readFixed(x.Pos(), p, ty)), ty.(VPrim).Args[0]
	}
	if c.Later {
		fail(x.Pos(), "a func literal can't look through a pointer, because what is there may change before it runs. Copy the value to a variable first")
	}
	if !c.Owner {
		fail(x.Pos(), "only a checked func can look through a pointer. What is there can change, and here the answer must always be the same")
	}
	if c.forEverybody(ty.(VPrim).Args[0]) {
		fail(x.Pos(), "%s can be used by several goroutines at once, so a copy of what it points to could be half written", c.show(p))
	}
	c.notGhost(x.Pos(), p)
	c = c.uncover(p)
	i := c.find(p)
	what := "that " + c.show(p) + " may be read here"
	if v := c.pointedAt(p); i < 0 && v != nil {
		return c.quote(c.viewed(x.Pos(), v.view)), v.elem
	}
	if i < 0 {
		c.whichOne(p, ty.(VPrim).Args[0], try(func() { c.notHeld(x.Pos(), p, what) }))
	}
	c.isThere(x.Pos(), c.Held[i], what)
	c.used(c.Held[i], false)
	if c.Held[i].Volatile {
		if c.Spec {
			fail(x.Pos(), "a contract can't say what is in %s: %s", c.show(p), whyVolatile)
		}
		return c.quote(prim("volatile", c.Held[i].Val, VLit{int64(x.Pos())})), ty.(VPrim).Args[0] // no other place reads the same
	}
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
		return TPrim{Op: "*", Args: []Term{t}}, VUniv{Level: 0}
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
	case "whenIs":
		return c.whenIs(e)
	case "owed", "coming", "drained":
		return c.count(id, e)
	case "arrives":
		return c.arrives(id, e)
	case "ends", "ended":
		return c.endWord(id, e)
	case "owns", "reads", "sends", "receives", "shared", "frozen":
		if c.Spec && c.Owner {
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
		c.Env = append(Env(nil), c.Env...)
		for i, l := range c.Locals {
			if l.Entry != nil {
				c.Env[i] = l.Entry
			}
		}
		t, ty := c.infer(e.Args[0])
		return c.quote(eval(c.Env, t)), ty // worked out here, where the variables have their old values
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
	call = c.method(call)
	var args []argument
	var head Expr = call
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
	switch e.(type) {
	case *AddressOf, *Recv, *TypeAssert:
		return true
	case *FuncLit, *Routine:
		return c.Owner && !c.Spec && !c.pureLit(e)
	}
	g, _, _ := c.callee(e)
	ch, _ := c.makesChan(e)
	return g != nil || ch != nil || c.localCall(e) != nil || c.isValueCall(e)
}

// effect runs e, and then the rest with its value. want is the type that is
// needed, or nil.
func (c Ctx) effect(e Expr, want Value, then func(Ctx, Term, Value) Term) Term {
	if want != nil && (isIface(want) || isFixed(want)) && c.Owner && c.effectful(e) {
		return c.effect(e, nil, func(c Ctx, t Term, ty Value) Term { return then(c, c.fitTo(e, t, ty, want), want) })
	}
	fits := func(ty Value) {
		if want != nil {
			c.fits(e, ty, want)
		}
	}
	if a, ok := e.(*AddressOf); ok && c.Owner {
		lit, ok := a.X.(*StructLit)
		if !ok {
			return c.hoist(a.X, false, func(c Ctx, x Expr) Term {
				c, p, ty := c.pointTo(x, "&"+c.placeText(x))
				fits(ty)
				return then(c, c.quote(p), ty)
			})
		}
		t, elem := c.structLit(lit)
		return c.place(a.At, eval(c.Env, t), elem, fits, then)
	}
	if a, ok := e.(*TypeAssert); ok && c.Owner {
		c, v, ty := c.asserted(a)
		if want != nil && isFixed(ty) {
			return then(c, c.fitTo(e, c.quote(v), ty, want), want)
		}
		fits(ty)
		return then(c, c.quote(v), ty)
	}
	if lit := asLit(e); lit != nil && c.Owner && !c.Spec && !c.pureLit(e) {
		return c.putAway(lit, want, then)
	}
	if r, ok := e.(*Recv); ok && c.Owner {
		return c.receiveOne(r, func(c Ctx, t Term, ty Value) Term {
			fits(ty)
			return then(c, t, ty)
		})
	}
	if call, ty := c.makesChan(e); call != nil && c.Owner {
		fits(ty)
		return c.makeChan(call, ty, then)
	}
	if g, _, _ := c.callee(e); (g != nil || c.localCall(e) != nil || c.isValueCall(e)) && c.Owner {
		var wants []Value
		if want != nil {
			wants = []Value{want}
		}
		return c.effects(e, wants, func(c Ctx, vals []Value) Term {
			if len(vals) == 0 {
				return then(c, nil, noResult)
			}
			return then(c, c.quote(vals[0]), c.Last[0])
		})
	}
	if want == nil {
		t, ty := c.infer(e)
		return then(c, t, ty)
	}
	return then(c, c.check(e, want), want)
}

// place puts a struct in new memory. Nobody can have a pointer to that yet.
func (c Ctx) place(at token.Pos, v, elem Value, fits func(Value), then func(Ctx, Term, Value) Term) Term {
	ty := prim("*", elem)
	fits(ty)
	if hasMutex(elem) {
		return c.newShared(at, v, elem, ty, then)
	}
	out := c.hidden("&"+c.show(elem), ty)
	p := out.Env[c.level()]
	out = out.unlikeHeld(p, ty, elem)
	out = out.hold(cell{Ptr: p, Val: v, Type: elem})
	return then(out, out.quote(p), ty)
}

// unlikeHeld says that p, which points to new memory, isn't nil or anything that is held.
func (c Ctx) unlikeHeld(p, ty, elem Value) Ctx {
	out := c.assume(prim("same", p, null(ty)), false)
	for _, m := range c.Held {
		if equal(c.level(), m.Type, elem) {
			out = out.assume(either(m.Unless, negate(prim("same", p, m.Ptr))), true)
		}
	}
	return out
}

// later makes sure that nothing that was read from volatile memory before is what one reads now.
// Each place in the code that reads has its own answer already. But a call can run the same
// place again.
func (c Ctx) later() Ctx {
	if !slices.ContainsFunc(c.Held, func(m cell) bool { return m.Volatile }) {
		return c
	}
	c.Held = append([]cell(nil), c.Held...)
	for i, m := range c.Held {
		if m.Volatile {
			c.Held[i].Val = prim("volatile", m.Ptr, VLit{m.Val.(VPrim).Args[1].(VLit).V.(int64) + 1})
		}
	}
	return c
}

// effects runs a call that can have any number of results. Their types are in Last.
func (c Ctx) effects(e Expr, want []Value, then func(Ctx, []Value) Term) Term {
	c = c.later()
	if k := c.localCall(e); k != nil {
		return c.callLocal(k, e.(*Call), func(c Ctx, vals []Value) Term {
			return then(c, c.fitResults(e, vals, want, k.results))
		})
	}
	if call, f, ty := c.valueCall(e); call != nil {
		return c.callValue(call, f, ty, func(c Ctx, vals []Value) Term {
			return then(c, c.fitResults(e, vals, want, c.Last))
		})
	}
	g, id, args := c.callee(e)
	if out, ok := c.inCluster(e.(*Call), g, id, args, want, then); ok {
		return out
	}
	return c.runArgs(e.(*Call), g, id, args, func(c Ctx, args []argument) Term {
		return c.effectsOf(e, g, id, args, want, then)
	})
}

func (c Ctx) isValueCall(e Expr) bool {
	call, _, _ := c.valueCall(e)
	return call != nil
}

// fitResults makes sure that a call gives as many results as are needed, and of these types.
func (c Ctx) fitResults(e Expr, vals, want, types []Value) []Value {
	if want != nil && len(want) != len(types) {
		if len(types) == 0 {
			fail(e.Pos(), "this has no result")
		}
		fail(e.Pos(), "this has %s, and %d needed here", plural(len(types), "result"), len(want))
	}
	vals = slices.Clone(vals)
	for i := range want {
		vals[i] = eval(c.Env, c.fitTo(e, c.quote(vals[i]), types[i], want[i]))
	}
	return vals
}

func (c Ctx) effectsOf(e Expr, g *Global, id *Ident, args []argument, want []Value, then func(Ctx, []Value) Term) Term {
	c.onlyStarts(id.At, g.Decl)
	var need Value
	if len(want) == 1 {
		need = want[0]
	}
	out, vals, types := c.call(c.method(e.(*Call)), g, id, args, need)
	out.Busy = nil
	if want != nil && len(want) != len(types) {
		if len(types) == 0 {
			fail(e.Pos(), "this has no result")
		}
		fail(e.Pos(), "%s has %s, and %d needed here", id.Name, plural(len(types), "result"), len(want))
	}
	for i := range want {
		vals[i] = eval(out.Env, out.fitTo(e, out.quote(vals[i]), types[i], want[i]))
	}
	out.Last = types
	return then(out, vals)
}

// call takes what a func requires, forgets the rest of what it could change, and
// gives what it ensures.
func (c Ctx) call(e *Call, g *Global, id *Ident, args []argument, need Value) (Ctx, []Value, []Value) {
	if g.Decl.Any && len(args) > g.Arity {
		for _, a := range args[g.Arity:] {
			c.shown(a, id)
		}
		args = args[:g.Arity]
	}
	args = slices.Clone(args)
	for i, a := range args {
		if x, ok := a.Expr.(*AddressOf); ok && a.term == nil && isPlace(x.X) {
			in, p, ty := c.pointTo(x.X, c.placeText(x.X))
			c, args[i].term, args[i].typ = in, in.quote(p), ty
			continue
		}
		if _, ok := a.Expr.(*Ident); !ok && c.borrows(id, i) == "owns" && isPlace(a.Expr) && a.term == nil {
			if _, ty := c.peek(a.Expr); isSlice(ty) { // it needs a name to be put back
				name := &Ident{At: a.Pos(), Name: fmt.Sprintf("·%d", a.Pos())}
				in := c.inner()
				in = in.shareSlice(name, a.Expr, a.Expr)
				in.Scope = c.Scope
				c, args[i].Expr = in, name
			}
		}
	}
	args, known := c.given(args)
	count := len(args)
	args = c.complete(e, id, g.Type, args, need)
	if len(args) != g.Arity {
		fail(e.Pos(), "%s takes %s, not %d", id.Name, plural(g.Arity, "argument"), len(args))
	}
	ty := g.Type
	var vals Env
	var params []Local
	written := map[int]int{} // which variables it writes to, by parameter
	for i, a := range args {
		pi := ty.(VPi)
		how := ""
		if lends(pi.Dom) {
			if how = borrowed(g.Decl, pi.Name); how == "" && c.looksAt(g, i) {
				how = "reads"
			}
		}
		if how == "owns" {
			x, ok := a.Expr.(*Ident)
			if !ok {
				fail(a.Pos(), "%s changes the elements of this, so it has to be a variable", id.Name)
			}
			written[i] = c.writable(x, "let "+id.Name+" write to")
		}
		if how != "" && a.term == nil {
			a.term, a.typ = c.peek(a.Expr)
			if _, name := a.Expr.(*Ident); !name && isMap(pi.Dom) && g.changes() {
				fail(a.Pos(), "%s changes something too, and that could be this map", id.Name)
			}
		}
		in := c
		if i < len(g.Decl.Params)+len(g.Decl.TParams) && isFunc(pi.Dom) {
			in.Named = callsOf(g.Decl, pi.Name) != nil || saysOwns(g.Decl.Requires, pi.Name)
		}
		in.Lending = isIface(pi.Dom) && (claimsOf(g.Decl.Requires, pi.Name) || isIface(pi.Dom) && i == 0 && g.Decl.Iface == nil && g.Decl.Method && !c.isFree(ifaceName(pi.Dom)))
		v := eval(c.Env, in.arg(a, pi.Dom))
		if isFunc(pi.Dom) && callsOf(g.Decl, pi.Name) != nil && !c.surelyMade(v) && (neverPure(pi.Dom) || !c.isPure(v)) {
			c.mustProve(a.Pos(), "that this func isn't nil", negate(prim("same", v, nilFunc(pi.Dom))))
		}
		if isFunc(pi.Dom) && !in.Named && g.Decl.Body != nil && !neverPure(pi.Dom) && !c.isPure(v) {
			fail(a.Pos(), "%s takes %s for a pure func, and this isn't one. If it's only called until %s returns, add to its contract: requires calls(%s)", id.Name, pi.Name, id.Name, pi.Name)
		}
		l := Local{Name: pi.Name, Type: pi.Dom}
		if i < len(g.Kinds) {
			l.Kind = g.Kinds[i]
		}
		params, vals = append(params, l), append(vals, v)
		ty = pi.Cod(v)
	}
	for i, ch := range known {
		// Types that were left out are arguments too, so look for it from the end.
		if p := params[len(params)-count+i]; receivable(p.Type) && !claimsEnd(g.Decl.Requires, p.Name) && !countsFor(g.Decl.Requires, p.Name) {
			fail(args[len(args)-count+i].Expr.Pos(), "%s has a promise about how many values come, and %s could receive some without anybody knowing. Its requires needs receives(%s) or owns(<-%s), or owed(%s) == n if it only sends, or its type chan<-", c.show(ch), id.Name, p.Name, p.Name, p.Name)
		} else if !isChan(p.Type) {
			fail(args[len(args)-count+i].Expr.Pos(), "%s has a promise about how many values come, so %s has to know that it's a channel", c.show(ch), id.Name)
		}
	}
	for i, k := range written {
		for j := range vals {
			if x, ok := args[j].Expr.(*Ident); ok && j != i && c.lookup(x.Name) == k {
				fail(x.At, "%s writes to %s, so it can't get it twice", id.Name, x.Name)
			}
			if j != i {
				c.noOverlap(id, args[j], c.Locals[k])
			}
		}
	}
	types := results(ty)
	names := resultNames(g.Decl)
	now := &called{fn: g.Decl.Name, args: make([]string, len(vals)), vals: make([]Value, len(vals)), results: make([]string, len(types))}
	for i, v := range vals {
		if c.hasName(params[i].Type) && !isNilChan(v) && !(c.mayEnd(params[i].Type) && c.surelyEnds(v)) {
			now.args[i], now.vals[i] = c.nameOf(v), v
		}
	}
	c, putBack := c.cutOut(e, id, args, vals)
	before := c.Held
	f := c.frame(params, vals)
	f.Entry = nil
	f = f.take(g.Decl.Requires, e.Pos(), "what "+id.Name+" requires", id.Name, nil)
	c.quietly(e.Pos(), g.Decl)
	c.passesOn(e.Pos(), g.Decl, params)
	now.left = f.Held
	for _, m := range before {
		if at, ok := c.Busy[m.ID]; ok {
			if i := slices.IndexFunc(f.Held, func(o cell) bool { return o.ID == m.ID }); i < 0 || f.Held[i].Read != m.Read {
				fail(at, "%s gets %s, and this func uses it too while %s runs", id.Name, c.show(m.Ptr), id.Name)
			}
		}
	}
	c.noteWait(&wait{at: id.At, call: now})
	f.Entry = &before
	news := map[int]Value{}
	for i, k := range written {
		f = f.hidden("("+c.Locals[k].Name+" after "+id.Name+")", params[i].Type)
		v := f.Env[f.level()-1]
		news[k] = v
		if isMap(params[i].Type) {
			f = f.assume(sameKey(vBool, prim("made", v), prim("made", vals[i])), true)
		} else {
			f = f.assume(prim("==", prim("len", v), prim("len", vals[i])), true)
		}
		f = f.add(Local{Name: params[i].Name, Type: params[i].Type, ID: f.level(), Entry: vals[i]}, v)
	}
	var out []Value
	for i, r := range types {
		name := resultOf + id.Name
		if i > 0 {
			name = names[i] + " of " + id.Name
		}
		f = f.hidden(name, r)
		out = append(out, f.Env[f.level()-1])
		f = f.add(Local{Name: names[i], Type: r, ID: f.level()}, out[i])
	}
	f = f.outside(id.At, g)
	f = f.give(g.Decl.Ensures, id.Name).empty()
	f = f.worksOutside(id.At, g, params, out, types)
	// If the ensures says what a result is, use that.
	for _, fact := range f.Facts[len(c.Facts):] {
		if eq, ok := fact.V.(VPrim); ok && fact.Is && (eq.Op == "==" || eq.Op == "same") {
			for i, r := range out {
				if equal(f.level(), eq.Args[0], r) {
					out[i] = eq.Args[1]
				} else if equal(f.level(), eq.Args[1], r) {
					out[i] = eq.Args[0]
				}
			}
		}
	}
	for i, v := range vals {
		if now.vals[i] != nil && receivable(params[i].Type) {
			f.Passed = append(f.Passed[:len(f.Passed):len(f.Passed)], passed{v, g.Decl.Name, i})
		}
	}
	for i, v := range out {
		if !c.hasName(types[i]) || isNilChan(v) {
			continue
		}
		isNew := f.ownName(v) == unknownChan
		f = f.nameChan(v, fmt.Sprintf("%d/%d", id.At, i))
		if name := f.ownName(v); !c.mayEnd(types[i]) {
			now.results[i] = name
		} else if f.logging() {
			f.Thread.log.ends[name] = true
			if !f.surelyEnds(v) {
				now.results[i] = name
			}
		}
		if isNew && receivable(types[i]) && f.find(end(v)) < 0 {
			f.Duties = append(f.Duties[:len(f.Duties):len(f.Duties)], v)
		}
	}
	for i, v := range out {
		if says := c.mayEnd(types[i]) || saysEnds(g.Decl.Ensures, names[i]); says && c.hasName(types[i]) && !isNilChan(v) {
			f.linked(id.At, v, f.ownName(v), g.Decl.Body == nil)
		}
		if g.Decl.Body == nil {
			f.madeOutside(id.At, types[i], v)
		}
	}
	if id.Name == "errors.As" {
		f = f.foundError(e.Pos(), vals, out[0])
	}
	f = putBack(f.unframe(c))
	for k, v := range news {
		if to := c.Locals[k].View; to != nil {
			f = f.setView(e.Pos(), to, v)
			continue
		}
		f = f.add(c.Locals[k], v)
	}
	f.Args, f.ArgHeld = vals, before
	return f, out, types
}

// shown checks an argument for ...any. The func looks at it while it runs, and doesn't
// keep it. It may also call its method String or Error. If that panics, fmt says so in the
// text, so it doesn't matter what the method requires, but it can't change memory.
func (c Ctx) shown(a argument, id *Ident) {
	t, ty := c.peek(a.Expr)
	if isPointer(ty) {
		p := eval(c.Env, t)
		if !c.proves(prim("same", p, null(ty))) {
			if err := try(func() { c.load(a.Expr, p, ty) }); err != nil {
				err.Msg = id.Name + " could look at what this points to: " + err.Msg
				panic(err)
			}
		}
	}
	if isIface(ty) {
		c.showsIface(a, id, eval(c.Env, t), ty)
	}
	for _, m := range []string{"String", "Error"} {
		if g := c.Globals[typeName(ty)+"."+m]; g != nil && g.checked() && g.changes() {
			fail(a.Pos(), "%s could call %s here, which changes memory", id.Name, m)
		}
	}
}

// ---- Statements

func (c Ctx) do(s *Do, next func(Ctx) Term) Term {
	if t := c.groupCall(s.Call, next); t != nil {
		return t
	}
	if t := c.mutexCall(s.Call, next); t != nil {
		return t
	}
	if _, ok := s.Call.(*Recv); ok {
		return c.hoist(s.Call, true, func(c Ctx, x Expr) Term {
			return c.receive(x.(*Recv), true, func(c Ctx, _, _, _ Value) Term { return next(c) })
		})
	}
	if call := c.builtinCall(s.Call, "close"); call != nil {
		return c.closeCall(call, next)
	}
	if x, ty := c.cancelFunc(s.Call); x != nil {
		return next(c.cancels(s.Call.Pos(), x, ty))
	}
	if call := c.builtinCall(s.Call, "copy"); call != nil {
		return c.copyCall(call, next)
	}
	if call := c.builtinCall(s.Call, "delete"); call != nil {
		return c.deleteCall(call, next)
	}
	if call := c.builtinCall(s.Call, "panic"); call != nil {
		if len(call.Args) != 1 {
			fail(call.Pos(), "panic needs one argument")
		}
		return c.hoist(call.Args[0], false, func(c Ctx, x Expr) Term {
			c.infer(x)
			c.mustProve(call.Pos(), "that this panic is never reached", VLit{false})
			return TLit{false} // nothing gets here
		})
	}
	return c.hoist(s.Call, true, func(c Ctx, call Expr) Term {
		if g, _, _ := c.callee(call); g == nil && c.localCall(call) == nil && !c.isValueCall(call) {
			c.infer(call) // reports what is wrong with it, if anything is
			fail(call.Pos(), "this call does nothing, because a pure func only gives a result")
		}
		if !c.Owner {
			c.infer(call) // reports that this isn't the place
		}
		return c.effects(call, nil, func(c Ctx, _ []Value) Term { return next(c) })
	})
}

// assignEffect handles x := e and x, err := f(y), where e or f can use memory.
func (c Ctx) assignEffect(s *Assign, next func(Ctx) Term) Term {
	targets := make([]Local, len(s.Names))
	fresh := false
	var want Value
	if s.Type != nil {
		t, _ := c.typ(s.Type)
		want = eval(c.Env, t)
	}
	for i, id := range s.Names {
		if id.Name == "_" {
			continue
		}
		if old := c.lookup(id.Name); s.Define && len(s.Names) > 1 && old >= 0 && c.Locals[old].ID >= c.Scope {
			targets[i] = c.target(id, false) // := only declares those that are new
			continue
		}
		fresh = true
		targets[i] = c.target(id, s.Define)
		if want != nil {
			targets[i].Type, targets[i].ID = want, -1
		}
	}
	if s.Define && !fresh && s.Type == nil && len(s.Names) > 1 {
		fail(s.At, "there is no new variable on the left, so use = instead")
	}
	set := func(c Ctx, vals, types []Value) Term {
		if len(vals) != len(s.Names) {
			if len(vals) == 0 {
				fail(s.Values[0].Pos(), "this has no result")
			}
			fail(s.At, "%s, but %s", plural(len(s.Names), "variable"), plural(len(vals), "value"))
		}
		for i, val := range vals {
			v := targets[i]
			if s.Names[i].Name == "_" {
				continue
			}
			if v.Type == nil {
				v.Type, v.ID = types[i], c.level()
				if x, ok := val.(VVar); ok && x.Level < len(c.Locals) && c.Locals[x.Level].Hidden { // a nicer name in messages
					c.Locals = append([]Local(nil), c.Locals...)
					c.Locals[x.Level].Name = s.Names[i].Name
				}
			} else {
				val = eval(c.Env, c.fitTo(s.Values[0], c.quote(val), types[i], v.Type))
				if v.ID < 0 {
					v.ID = c.level()
				}
			}
			c = c.add(v, val)
		}
		return next(c)
	}
	if len(s.Names) == 1 {
		return c.effect(c.named(s.Values[0]), targets[0].Type, func(c Ctx, t Term, ty Value) Term {
			if equal(c.level(), ty, noResult) {
				return set(c, nil, nil)
			}
			return set(c, []Value{eval(c.Env, t)}, []Value{ty})
		})
	}
	if r, ok := s.Values[0].(*Recv); ok {
		if len(s.Names) != 2 {
			fail(s.At, "a receive gives one or two values")
		}
		return c.receive(r, true, func(c Ctx, v, ty, ok Value) Term { return set(c, []Value{v, ok}, []Value{ty, vBool}) })
	}
	if g, _, _ := c.callee(s.Values[0]); g == nil && c.localCall(s.Values[0]) == nil && !c.isValueCall(s.Values[0]) {
		fail(s.At, "%s, but one value", plural(len(s.Names), "variable"))
	}
	return c.effects(s.Values[0], nil, func(c Ctx, vals []Value) Term { return set(c, vals, c.Last) })
}

func (c Ctx) store(s *Store, next func(Ctx) Term) Term {
	return c.hoist(s.Value, true, func(c Ctx, value Expr) Term {
		c.mayWrite(s.Place)
		want := c.typeOf(s.Place)
		if g, _, _ := c.callee(value); g != nil && g.changes() && throughMemory(s.Place) {
			fail(value.Pos(), "this call could change where the result goes, so give it a line of its own first")
		}
		if f, ok := s.Place.(*Sel); ok && lends(want) && c.Grows[f.Name] && appended(value) == nil && !c.handedOver(value) {
			c.needsOwn(value.Pos(), f.Name, want)
		}
		if _, ok := s.Place.(*Deref); ok && lends(want) && c.Grows["*"] && appended(value) == nil && !c.handedOver(value) {
			fail(value.Pos(), "something here writes to a slice or a map through a pointer to it, so this needs one of its own: make(...), or a variable that isn't used again")
		}
		if lends(want) {
			if e, ok := s.Place.(*Call); ok && e.Bracket && c.deep(e.Fn) && appended(value) == nil {
				c.own(value, levels(want))
			} else if levels(want) > 1 && c.deep(s.Place) {
				c.allNew(value, levels(want))
			}
		}
		c, value = c.appendTo(s.Place, value)
		if _, scalar := want.(VPrim); !scalar || lends(want) {
			if e, ok := s.Place.(*Call); !ok || !e.Bracket || lends(want) {
				c = c.replaces(s.Place, c.builtinCall(s.Value, "append"))
			}
		}
		return c.effect(value, want, func(c Ctx, t Term, _ Value) Term {
			return c.put(s.Place, t, next)
		})
	})
}

// needsOwn reports a slice or a map that others may have, where that can't be.
func (c Ctx) needsOwn(at token.Pos, field string, ty Value) {
	if isMap(ty) {
		fail(at, "something writes to the map in %s, so it needs one of its own: make(...), or a variable that isn't used again", field)
	}
	fail(at, "%s grows with append, so it needs a slice of its own: make(...), or a variable that isn't used again", field)
}

// typeOf gives the type of a place to write to. An element of a map doesn't have to be
// there yet.
func (c Ctx) typeOf(place Expr) Value {
	if e, ok := place.(*Call); ok {
		if _, ty := c.peek(e.Fn); isMap(ty) {
			return ty.(VPrim).Args[1]
		}
	}
	_, ty := c.peek(place)
	return ty
}

// mayWrite makes sure that we own the memory that a place is in, if it is in any.
func (c Ctx) mayWrite(place Expr) {
	var x Expr
	switch p := place.(type) {
	case *Call:
		if _, ty := c.peek(p.Fn); isMap(ty) {
			c.mayWriteMap(p.Fn)
			return
		} else if isArray(ty) {
			c.mayWrite(p.Fn)
			return
		}
		id, ok := p.Fn.(*Ident)
		if !ok {
			c.mayWrite(p.Fn)
			return
		}
		if i := c.lookup(id.Name); i >= 0 && c.Locals[i].View != nil {
			return
		}
		c.writable(id, "write to")
		return
	case *Sel:
		c.promote(p)
		x = p.X
	case *Deref:
		x = p.X
	default:
		return
	}
	t, ty := c.peek(x)
	if isFixed(ty) {
		c.noFixedWrite(x.Pos(), eval(c.Env, t))
	}
	if !isPointer(ty) {
		c.mayWrite(x)
	} else if v := c.pointedAt(eval(c.Env, t)); v != nil && c.find(v.ptr) < 0 {
		c.viewed(x.Pos(), v.view) // the rest is up to setView
	} else if c.Owner { // if not, reading it is refused already
		c.owned(x, eval(c.Env, t), ty.(VPrim).Args[0])
	}
}

// owned finds the memory that p points to, to write to it. p was written as x.
func (c Ctx) owned(x Expr, p, elem Value) int {
	c.notGhost(x.Pos(), p)
	if c.forEverybody(elem) {
		fail(x.Pos(), "%s can be used by several goroutines at once, so it can't be replaced by another one", c.show(p))
	}
	i := c.find(p)
	what := "that " + c.show(p) + " may be written to here"
	if i < 0 {
		c.whichOne(p, elem, try(func() { c.notHeld(x.Pos(), p, what) }))
	}
	c.isThere(x.Pos(), c.Held[i], what)
	if c.Held[i].Frozen {
		fail(x.Pos(), "can't write to %s any more: %s", c.show(p), c.whyFrozen(c.Held[i]))
	}
	if c.Held[i].Volatile {
		fail(x.Pos(), "can't write to %s any more: %s", c.show(p), whyVolatile)
	}
	if c.Held[i].Read {
		if top := c.whole(c.Held[i]); top.Locked.IsValid() {
			fail(x.Pos(), "%s was locked%s with RLock, which only lets this func read. To write to %s, use Lock", c.show(top.Ptr)+"."+mutexOf(top.Type), c.onLine(top.Locked), c.show(p))
		}
		fail(x.Pos(), "this func may only read %s. To write, it needs owns(%s) in its requires", c.show(p), c.show(p))
	}
	if len(c.Held[i].Readers) > 0 {
		c.race(x.Pos(), c.Held[i], "can't prove that "+c.show(p)+" may be written to here")
	}
	c.used(c.Held[i], true)
	return i
}

// whole finds the memory that m belongs to in the end.
func (c Ctx) whole(m cell) cell {
	for _, o := range c.Held {
		if m.Parent != 0 && o.ID == m.Parent {
			return c.whole(o)
		}
	}
	return m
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
		case *Call: // the index is worked out after the call, but in Go it may be before
			_, number := x.Args[0].(*Num)
			_, text := x.Args[0].(*Str)
			_, name := x.Args[0].(*Ident)
			if !number && !text && !name {
				return true
			}
			if place = x.Fn; place != nil {
				if _, ok := place.(*Ident); !ok {
					return true
				}
			}
			return false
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
	case *Call:
		return c.putElement(x, t, next)
	case *Deref:
		p, ty := c.infer(x.X)
		return next(c.write(x.X, eval(c.Env, p), ty.(VPrim).Args[0], eval(c.Env, t)))
	case *Sel:
		c.promote(x)
		s, ty := c.peek(x.X)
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
			if n == x.Name {
				c.keeps(data.D, n, eval(data.Args, data.D.Cons[0].Fields[data.D.field(n)]), eval(c.Env, t))
			}
		}
		for _, r := range data.D.requires(data.Args, eval(c.Env, con)) {
			c.mustProve(x.At, "what "+data.D.Name+" requires, after this assignment", r)
		}
		if pointer {
			return next(c.write(x.X, p, data, eval(c.Env, con)))
		}
		return c.put(x.X, con, next)
	}
	panic("put")
}

// write replaces what p points to. p was written as x.
func (c Ctx) write(x Expr, p, elem, v Value) Ctx {
	if to := c.pointedAt(p); to != nil && c.find(p) < 0 {
		return c.setView(x.Pos(), to.view, v)
	}
	i := c.owned(x, p, elem)
	c.Held = append([]cell(nil), c.Held...)
	c.Held[i].Val = v
	return c
}

// ---- Loops

// ownerLoop is loop for a checked func. Memory that a round may change is
// forgotten too. A loop holds the same memory before every round, so there is no
// need to say so. Whether it ends is in loops.go.
//
// What a struct requires of memory is an invariant if it can be. The checker
// starts with all of it, and drops what a round doesn't keep.
func (c Ctx) ownerLoop(s *For, after func(Ctx) Term) Term {
	if c.loopCalls(s.Cond) {
		// The call runs every round, so it belongs inside.
		body := *s.Body
		stop := &If{At: s.At, Cond: &Not{s.Cond.Pos(), s.Cond}, Then: &Block{List: []Stmt{&Jump{At: s.At, Go: token.BREAK}}, End: s.At}}
		body.List = append([]Stmt{stop}, body.List...)
		loop := *s
		loop.Cond, loop.Body = &Ident{At: s.At, Name: "true"}, &body
		s = &loop
	}
	drop := map[dropped]bool{}
	for {
		again := false
		out := func() (out Term) {
			defer func() {
				if r := recover(); r != nil {
					if j, ok := r.(joined); ok && j.loop == s {
						c, again = c.join(j), true
						return
					}
					if all, ok := r.(droppedAll); ok && all[0].loop == s {
						for _, d := range all {
							again = again || !drop[d]
							drop[d] = true
						}
						return
					}
					d, ok := r.(dropped)
					if !ok || d.loop != s {
						panic(r)
					}
					again = again || !drop[d]
					drop[d] = true
				}
			}()
			return c.rounds(s, drop, after)
		}()
		if !again {
			return out
		}
	}
}

// dropped is a condition that a loop doesn't keep. It's thrown to start again.
type dropped struct {
	loop    *For
	cell, i int
}

// joined says that a round leaves goroutines running. It's thrown to start again, with
// those there from the beginning: they may be from earlier rounds.
type joined struct {
	loop    *For
	started []*routine
	readers map[int][]token.Pos // by the ID of what they read
}

func (c Ctx) join(j joined) Ctx {
	n := len(c.Started)
	c.Started = c.Started[:n:n]
	c.Begun = c.Begun[:len(c.Begun):len(c.Begun)]
	for _, r := range j.started {
		many := *r
		many.many = true
		many.common = min(r.common, len(c.Chans)) // others are from an earlier round
		c.Begun = append(c.Begun, &many)
		// Only what is there outside the loop makes sense after it.
		unknown := func(g gone) bool { return !c.knows(g.ptr) }
		many.locks = slices.DeleteFunc(slices.Clone(r.locks), unknown)
		many.drains = slices.DeleteFunc(slices.Clone(r.drains), unknown)
		many.empty = slices.DeleteFunc(slices.Clone(r.empty), func(ch Value) bool { return !c.knows(ch) })
		c.Started = append(c.Started, &many)
	}
	c.Held = append([]cell(nil), c.Held...)
	for i, m := range c.Held {
		k := len(m.Readers)
		c.Held[i].Readers = append(m.Readers[:k:k], j.readers[m.ID]...)
	}
	return c
}

// leftRunning throws joined if a round, which began with top and ended with c, has started
// goroutines that nobody has waited for yet. base is what every round needs to hold.
func (c Ctx) leftRunning(s *For, top Ctx, base []cell) {
	j := joined{s, nil, map[int][]token.Pos{}}
	for _, r := range c.Started {
		if slices.ContainsFunc(top.Started, func(o *routine) bool { return o == r || o.many && o.at == r.at }) {
			continue // the caller reports it if some of them were waited for
		}
		if r.depth >= top.level() {
			fail(s.At, "the goroutine started%s has a WaitGroup from inside this loop, so it must be waited for in the same round", c.onLine(r.at))
		}
		if r.leaves != "" {
			fail(s.At, "the goroutine started%s must be waited for in the same round, because %s", c.onLine(r.at), r.leaves)
		}
		j.started = append(j.started, r)
	}
	for _, m := range base {
		i := c.find(m.Ptr)
		if i < 0 && isDuty(m.Type) {
			continue
		}
		if i < 0 {
			return // reported by the caller
		}
		for _, at := range c.Held[i].Readers {
			if !slices.Contains(m.Readers, at) {
				j.readers[m.ID] = append(j.readers[m.ID], at)
			}
		}
	}
	if len(j.started)+len(j.readers) > 0 {
		panic(j)
	}
}

func (c Ctx) loopCalls(cond Expr) bool {
	found := false
	visit(cond, func(n any) {
		if _, ok := n.(*Recv); ok {
			found = true
		}
		if call, ok := n.(*Call); ok && !call.Bracket {
			switch f := call.Fn.(type) {
			case *Ident:
				g := c.Globals[f.Name]
				found = found || f.Name == "cap" || g != nil && g.checked()
			case *Sel:
				found = found || c.Globals[f.Name] == nil && c.mayBeChecked(f)
			}
		}
	})
	return found
}

// mayBeChecked goes by the name of a method, because its receiver may not exist yet.
func (c Ctx) mayBeChecked(f *Sel) bool {
	for name, g := range c.Globals {
		if g.checked() && strings.HasSuffix(name, "."+f.Name) {
			return true
		}
	}
	return false
}

func (c Ctx) rounds(s *For, drop map[dropped]bool, after func(Ctx) Term) Term {
	top := c
	ids := c.changes(s)
	c.sameChannel(s, ids)
	for d := range drop {
		if d.loop == s && d.i == -3 {
			ids = append(ids, d.cell)
		}
	}
	ids = c.throughViews(s, ids)
	slices.Sort(ids)
	top = top.viewsInLoop(s, drop)
	for _, id := range ids {
		k := c.current(id)
		l := c.Locals[k]
		if l.View != nil { // it may be another part in each round
			l.New, l.View = l.New && !c.sharedBy(l), nil
		}
		top = top.unknown(l).kept(s, l, c.Env[k]).rows(s, l, c.Env[k], drop)
	}
	siteStays, clusterStays := dropped{s, changesSite, 0}, dropped{s, changesCluster, 0}
	top = top.outsideInLoop(s)
	forgetful := c.World != nil && c.World.good && c.writesCluster(s, nil)
	var goals []progress
	var errs []int
	if c.World != nil {
		errs = c.errorLists(ids)
	}
	empty := dropped{s, collecting, 1}
	calm := len(errs) > 0 && c.World.good && !drop[empty] && c.proves(c.noErrors(errs))
	if calm {
		top = top.assume(top.noErrors(errs), true)
	}
	if forgetful {
		up := passing(c.counters(s, ids))
		goals = c.goals(s, up, errs, drop)
		var lost droppedAll
		for _, g := range goals {
			if !c.proves(g.says(c, up)) {
				lost = append(lost, g.dropped(s))
			}
		}
		if lost != nil {
			panic(lost)
		}
		top = top.forgetCluster(!drop[siteStays], !drop[clusterStays])
		for _, g := range goals {
			top = top.assume(g.says(top, up), true)
		}
	}
	asks := dropped{s, askedBefore, 0}
	reads := !forgetful || !drop[clusterStays]
	if c.World != nil && drop[asks] && reads {
		top.Asked = append(top.Asked[:len(top.Asked):len(top.Asked)], used{field: -1})
	}
	top = top.collects(c, s, ids, drop)
	changes := c.writes([]Stmt{s})
	mine := func(m cell) bool { return !m.Read && len(m.Readers) == 0 } // a goroutine that reads it keeps it as it is
	// closing puts away what belongs to these structs.
	closing := func(c Ctx, at token.Pos, what string, known []cell) Ctx {
		if !changes {
			return c
		}
		for _, k := range known {
			i := c.find(k.Ptr)
			if i < 0 || !mine(c.Held[i]) {
				continue // reported below
			}
			c = c.close(i, at, what, "the loop", func(n int) {
				if d := (dropped{s, k.ID, n}); !drop[d] {
					panic(d)
				}
			})
		}
		return c
	}
	var tops []cell // structs that other memory belongs to, outermost first
	for _, m := range c.Held {
		if changes && mine(m) && guarded(m.Type) && !c.belongs(m, tops) {
			tops = append(tops, m)
		}
	}
	top.Held = closing(c, s.At, "what this loop needs to begin", tops).Held
	base := append([]cell(nil), top.Held...)
	forgot := map[int]bool{} // the counts that a round may change
	for i, m := range top.Held {
		if m.counts() && (drop[dropped{s, m.ID, -1}] || c.uses(s, m)) {
			forgot[m.ID] = true
			top = top.recount(i, " in the loop")
		}
	}
	top = top.didRun(s, c, ids, drop)
	var watched []cell // what steady says something about
	if changes {
		top.Held = append([]cell(nil), top.Held...)
		for i, m := range top.Held {
			if mine(m) && !isOpen(m.Type) && !isComing(m.Type) {
				var val Value
				top, val = top.steady(s, m, drop)
				top.Held[i].Val = val
				watched = append(watched, top.Held[i])
			}
		}
		for _, m := range tops {
			top = top.open(top.Held[top.find(m.Ptr)], "", func(i int) bool { return drop[dropped{s, m.ID, i}] })
		}
	}
	check := func(c Ctx, e Expr, want Value) Value {
		c.Spec = true
		return eval(c.Env, c.check(e, want))
	}
	counts := c.counters(s, ids)
	for _, k := range counts {
		top = k.assume(top, drop)
	}
	for _, e := range s.Invariants {
		c.mustProve(e.Pos(), "that this invariant is true when the loop starts", check(c, e, vBool))
		top = top.learnValue(check(top, e, vBool))
	}
	top.Held = keepDuties(top.Held)
	top, ends := top.beginRound(s)
	cond := eval(top.Env, top.check(s.Cond, vBool))
	round := top.assume(cond, true).sharpen()
	again := func(c2 Ctx) Term {
		c2.sameCounts(s, base, forgot)
		c2.sameViews(s, top, ids)
		if c.World != nil {
			c2.lost(len(top.Failures), c2.collected(s, top, drop), ". In a loop, errs = append(errs, err) works too, with errors.Join(errs...) at the end")
		}
		if c.World != nil && c.World.good && !forgetful && !(equal(c2.level(), c2.Now, c.Now) && equal(c2.level(), c2.Site, c.Site)) {
			fail(s.At, "this loop writes to the cluster in a way that the checker didn't expect")
		}
		for _, e := range s.Invariants {
			c2.mustProve(e.Pos(), "that a round of the loop keeps this invariant", check(c2, e, vBool))
		}
		if len(c2.Deferred) != len(top.Deferred) {
			fail(s.At, "defer only runs when the whole func ends, so it can't be used in a loop here")
		}
		c3 := closing(c2, s.At, "what the next round of this loop needs", tops)
		var changed droppedAll
		if len(c2.Asked) > len(top.Asked) && reads && !drop[asks] {
			changed = append(changed, asks)
		}
		if calm && !c2.proves(c2.noErrors(errs)) {
			changed = append(changed, empty)
		}
		if forgetful && !drop[siteStays] && !equal(c2.level(), c2.Site, top.Site) {
			changed = append(changed, siteStays)
		}
		if forgetful && !drop[clusterStays] && !equal(c2.level(), c2.Now, top.Now) {
			changed = append(changed, clusterStays)
		}
		for _, m := range watched {
			if i := c3.find(m.Ptr); i >= 0 {
				changed = append(changed, c3.stillSteady(s, m, c3.Held[i].Val, drop)...)
			}
		}
		for _, k := range counts {
			changed = append(changed, k.changed(c2, drop)...)
		}
		for _, g := range goals {
			if up := passing(counts); !c2.proves(g.says(c2, up)) {
				changed = append(changed, g.dropped(s))
			}
		}
		changed = append(changed, c2.rowsChanged(s, ids, top, drop)...)
		if changed != nil {
			panic(changed)
		}
		for _, m := range c3.Held {
			if m.mustUnlock() && !c3.among(base, m) {
				c3.stillLocked(s.Body.End, m)
			}
		}
		for _, m := range base {
			if isDuty(m.Type) {
				continue // it was called, and the next round can do that again
			}
			if i := c3.find(m.Ptr); i < 0 || c3.Held[i].Read != m.Read {
				if isOpen(m.Type) {
					c3.noRight(s.At, m.Ptr, "that "+c3.show(m.Ptr)+" is still open in the next round of this loop")
				}
				if isComing(m.Type) {
					c3.noEnd(s.At, m.Ptr, "that the next round of this loop still has "+c3.right(m.Ptr, m.Type, m.Read))
				}
				c3.notHeld(s.At, m.Ptr, "that the next round of this loop still holds "+c3.show(m.Ptr))
			}
		}
		c3.leftRunning(s, top, base)
		c3.roundEnds(s.At, top, base)
		c3.stillRan(s, drop)
		c2.sameChannel(s, ids)
		if !sameRoutines(c2.Started, top.Started) {
			fail(s.At, "this loop waits for a goroutine that was started before it, which can only be done once")
		}
		if s.Decreases != nil {
			check(c2, s.Decreases, vInt)
		}
		if _, ok := s.Cond.(*Known); !ok {
			ends.endRound(c2, check(c2, s.Cond, vBool))
		}
		return done
	}
	id, ok := s.Cond.(*Ident)
	endless := ok && id.Name == "true"
	if endless && !leaves(s.Body.List) {
		top.ended(s.At, nil) // nothing comes after it
	}
	in := round.inner()
	in.Continue = func(c2 Ctx) Term { return c2.leave(top).stmts(prefix(s.Post), again) }
	in.Break = func(c2 Ctx) Term { return after(c2.leave(top).dutiesAsBefore(c.Held)) }
	in = in.labelled(s.Label)
	in.stmts(s.Body.List, in.Continue)
	ends.surely(top)
	if endless {
		return done // only a break gets past it
	}
	return after(top.assume(cond, false).sharpen().dutiesAsBefore(c.Held))
}

func guarded(ty Value) bool {
	d, ok := ty.(VData)
	return ok && len(d.D.Guards) > 0
}

// belongs reports whether m is part of one of the structs in tops.
func (c Ctx) belongs(m cell, tops []cell) bool {
	for m.Parent != 0 {
		up := cell{}
		for _, x := range c.Held {
			if x.ID == m.Parent {
				up = x
			}
		}
		for _, t := range tops {
			if t.ID == m.Parent {
				return true
			}
		}
		m = up
	}
	return false
}

// writes reports whether statements may change memory.
func (c Ctx) writes(list []Stmt) bool {
	for _, s := range list {
		var found bool
		switch s := s.(type) {
		case *Store, *Do, *Go, *Send, *runLit:
			found = true
		case *Select:
			for _, k := range s.Cases {
				found = found || c.writes(prefix(k.Do)) || c.writes(k.Body.List)
			}
		case *Assign:
			found = s.Box || c.changesIn(s.Values)
		case *Return:
			found = c.changesIn([]Expr{s.X})
		case *Block:
			found = c.writes(s.List)
		case *If:
			found = c.changesIn([]Expr{s.Cond}) || c.writes(prefix(s.Init)) || c.writes(s.Then.List) || c.writes(s.Else)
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

// changesIn reports whether an expression may call something that changes memory. It
// goes by names.
func (c Ctx) changesIn(es []Expr) (found bool) {
	for _, e := range es {
		if e == nil {
			continue
		}
		visit(e, func(n any) {
			if call, ok := n.(*Call); ok {
				switch f := call.Fn.(type) {
				case *Ident:
					g := c.Globals[f.Name]
					i := c.lookup(f.Name)
					found = found || g != nil && g.checked() || i >= 0 && isFunc(c.Locals[i].Type)
				case *Sel:
					found = found || c.mayBeChecked(f)
				}
			}
		})
	}
	return found
}
