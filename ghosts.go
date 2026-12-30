package main

// ghosts.go: values that only proofs can see.
//
//	proof var cluster Cluster
//
//	trusted type client.Writer interface {
//		Create(ctx context.Context, obj client.Object, opts ...client.CreateOption) error
//			preserves owns(obj) && owns(&cluster)
//			ensures whenIs(obj, func(d *appsv1.Deployment) bool { return cluster.Deployment == old(view(*d)) })
//	}
//
// Such a variable is for something that the program only sees through calls, such as what is on
// a server. It's memory like any other, so a func that needs it says owns(&cluster). But no code
// can look at it or change it. Only contracts talk about it, so whatever is known about it comes
// from trusted ones. All of it is erased.
//
// In papers, this is called ghost state.
//
// whenIs is for the other half: contracts of an interface's methods that depend on the type of
// what somebody gives them.

import (
	"go/token"
	"slices"
)

// ghost gives the name of the variable that p points to, if it's one of these.
func (ck *Checker) ghostName(p Value) string {
	if v, ok := p.(VPrim); ok {
		for _, n := range ck.Ghosts {
			if v.Op == opaque+"&"+n {
				return n
			}
		}
	}
	return ""
}

func (c Ctx) notGhost(at token.Pos, p Value) {
	if n := c.ghostName(p); n != "" && !c.Spec && !c.Erased {
		fail(at, "%s is a proof var, so it isn't there when the program runs. Only contracts can use it", n)
	}
}

// ownGhosts is for a method that is called through an interface with the contract of m. If that
// says nothing of a proof var, then each call has one of its own, and nothing is known about it.
func (c Ctx) ownGhosts(m *Decl) Ctx {
	for _, g := range c.Changing {
		if c.ghostName(g.Ptr) == "" || slices.ContainsFunc(m.Requires, func(e Expr) bool { return mentionsIdent(e, g.name) }) {
			continue
		}
		c = c.hidden(g.name, g.Type)
		c.Cells++
		c = c.hold(cell{Ptr: g.Ptr, Val: c.Env[c.level()-1], Type: g.Type, ID: c.Cells})
	}
	return c
}

// hiding is a method that uses a proof var, in an interface that doesn't say so.
type hiding struct {
	at                token.Pos
	text, iface, name string
}

// hiddenBy is for a method of got that takes the place of m.
func (ck *Checker) hiddenBy(at token.Pos, got Value, text string, m *Global) {
	_, g := ck.promoted(at, got, shortName(m.Decl.Name))
	if g == nil {
		return
	}
	for _, n := range ck.Ghosts {
		says := func(d *Decl) bool {
			return slices.ContainsFunc(d.Requires, func(e Expr) bool { return mentionsIdent(e, n) })
		}
		if says(g.Decl) && !says(m.Decl) {
			if ck.Hides == nil {
				ck.Hides = map[string]hiding{}
			}
			ck.Hides[shortName(m.Decl.Name)] = hiding{at, text, m.Decl.Name, n}
		}
	}
}

// ofIface reports whether d is a method of an interface, and not of a type.
func ofIface(d *Decl) bool {
	if !d.Method || len(d.Params) == 0 {
		return false
	}
	k, ok := d.Params[0].Type.(*Known)
	return ok && isIface(k.V)
}

// quietly notes that a method of an interface is called that says nothing of some proof var. The
// caller takes it that nothing has changed there. That's wrong if the method hides something.
func (c Ctx) quietly(at token.Pos, d *Decl) {
	if !ofIface(d) || c.Through || !slices.ContainsFunc(c.Ghosts, func(n string) bool {
		return !slices.ContainsFunc(d.Requires, func(e Expr) bool { return mentionsIdent(e, n) })
	}) {
		return
	}
	if c.Quiet == nil {
		c.Checker.Quiet = map[string]token.Pos{}
	}
	c.Quiet[shortName(d.Name)] = at
}

// passesOn is for a trusted func that gets an interface with methods that use a proof var, such as
// CreateOrUpdate, which gets a client. It may call them, so its contract has to say what that does.
func (c Ctx) passesOn(at token.Pos, d *Decl, params []Local) {
	if d.Kind != "trusted" || ofIface(d) {
		return
	}
	for _, n := range c.Ghosts {
		says := func(d *Decl) bool {
			return slices.ContainsFunc(d.Requires, func(e Expr) bool { return mentionsIdent(e, n) })
		}
		if says(d) {
			continue
		}
		for _, p := range params {
			if !isIface(p.Type) {
				continue
			}
			for _, m := range c.methodsOf(ifaceName(p.Type)) {
				if says(m.Decl) {
					fail(at, "%s gets a %s, and its method %s uses %s. The contract of %s has to say what happens to %s, as in: preserves owns(&%s)",
						d.Name, ifaceName(p.Type), shortName(m.Decl.Name), n, d.Name, n, n)
				}
			}
		}
	}
}

// noneHidden makes sure that only code outside of this package calls the methods in Hides, such
// as the manager, which calls Reconcile. It has no part in any proof here.
func (ck *Checker) noneHidden() {
	for short, h := range ck.Hides {
		if at, ok := ck.Quiet[short]; ok {
			fail(h.at, "%s can't be used as this interface, because its method %s uses %s, and %s doesn't say so. The call%s relies on that",
				h.text, short, h.name, h.iface, (Ctx{Checker: ck}).onLine(at))
		}
	}
}

// whenIs checks whenIs(x, func(p *T) bool { return P }).
func (c Ctx) whenIs(e *Call) (Term, Value) {
	const how = "write whenIs(x, func(p *T) bool { return ... }), with a type for p"
	if !c.Spec || !c.Owner {
		fail(e.Pos(), "whenIs only makes sense in the contract of a checked or a trusted func")
	}
	if len(e.Args) != 2 {
		fail(e.Pos(), how)
	}
	f, ok := e.Args[1].(*FuncLit)
	if !ok || len(f.Type.Params) != 1 || len(f.Body.List) != 1 {
		fail(e.Args[1].Pos(), how)
	}
	ret, ok := f.Body.List[0].(*Return)
	if !ok || ret.X == nil {
		fail(e.Args[1].Pos(), how)
	}
	if r, _ := c.typ(f.Type.Result); !equal(c.level(), eval(c.Env, r), vBool) {
		fail(f.Type.Result.Pos(), how)
	}
	t, from := c.peek(e.Args[0])
	x := eval(c.Env, t)
	if !isIface(from) {
		fail(e.Args[0].Pos(), "whenIs needs an interface, but this has type %s", c.show(from))
	}
	p := f.Type.Params[0]
	want, _ := c.typ(p.Type)
	ty := eval(c.Env, want)
	tag, known := c.tag(ty)
	if !known || isIface(ty) {
		fail(p.Type.Pos(), "whenIs needs a type that is known while checking, and not an interface")
	}
	ptr := prim("unboxed", VLit{tag}, x)
	b, boxed := x.(VPrim)
	if boxed = boxed && b.Op == "boxed"; boxed && !identical(b.Args[0], VLit{tag}) {
		return TLit{true}, vBool
	}
	in := c
	if !boxed && isPointer(ty) { // nobody knows what is in x, so this only makes sure that P means something
		elem := ty.(VPrim).Args[0]
		in = in.hidden("*"+p.Name, elem)
		in = in.hold(cell{Ptr: ptr, Val: in.Env[in.level()-1], Type: elem, Read: true})
		if c.Entry != nil {
			before := append(slices.Clone(*c.Entry), in.Held[len(in.Held)-1])
			in.Entry = &before
		}
	}
	in = in.add(Local{Name: p.Name, Type: ty, ID: in.level()}, ptr)
	v := eval(in.Env, in.check(ret.X, vBool))
	if !boxed {
		v = VPrim{Op: opaque + "whenIs " + tag, Args: []Value{x, VLit{int64(e.Pos())}}}
	}
	return c.quote(v), vBool
}
