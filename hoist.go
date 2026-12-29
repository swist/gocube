package main

// hoist.go: calls in the middle of an expression.
//
//	if offset <= l.active.currentOffset() { ... }
//
// The theory has no calls that look at memory, or that give another answer each
// time. So the checker takes them out, as if they had a line of their own:
//
//	x := l.active.currentOffset()
//	if offset <= x { ... }
//
// That makes no difference as long as the call changes nothing. For && and ||, the
// right side only runs if it has to, so there it follows both ways separately.

import (
	"go/token"
)

// hoists reports whether there is a call to take out of e.
func (c Ctx) hoists(e Expr) bool {
	any := func(es ...Expr) bool {
		for _, e := range es {
			if e != nil && c.hoists(e) {
				return true
			}
		}
		return false
	}
	switch e := e.(type) {
	case *Tuple:
		return any(e.List...)
	case *Sel:
		return any(e.X)
	case *Recv:
		return true
	case *Not:
		return any(e.X)
	case *Unary:
		return any(e.X)
	case *Part:
		return any(e.X, e.From, e.To, e.Max)
	case *Deref:
		return any(e.X)
	case *AddressOf:
		return any(e.X)
	case *StructLit:
		return any(e.Values...)
	case *SliceLit:
		return any(e.Vals...)
	case *MapLit:
		return any(e.Keys...) || any(e.Vals...)
	case *Binary:
		if any(e.L) || c.nilSlice(e) != nil {
			return true
		}
		if e.Op == token.LAND || e.Op == token.LOR {
			l := c.check(e.L, vBool)
			return c.assume(eval(c.Env, l), e.Op == token.LAND).hoists(e.R)
		}
		return any(e.R)
	case *Call:
		if s, ok := e.Fn.(*Sel); ok && any(s.X) {
			return true
		}
		if f, ok := e.Fn.(*Call); ok && any(f) {
			return true
		}
		if call, _ := c.makesChan(e); call != nil {
			return true
		}
		if c.builtinCall(e, "make") != nil {
			return any(e.Args[1:]...)
		}
		if c.builtinCall(e, "cap") != nil || any(e.Args...) {
			return true
		}
		g, _, _ := c.callee(e)
		return g != nil
	}
	return false
}

// hoist takes the calls out of e, and goes on with what is left of it. If top is
// set, e itself may be a call that stays.
func (c Ctx) hoist(e Expr, top bool, then func(Ctx, Expr) Term) Term {
	if !c.Owner || e == nil || !c.hoists(e) {
		return then(c, e)
	}
	switch e := e.(type) {
	case *Tuple:
		return c.hoistAll(e.List, func(c Ctx, es []Expr) Term { return then(c, &Tuple{es}) })
	case *Sel:
		return c.hoist(e.X, false, func(c Ctx, x Expr) Term { return then(c, &Sel{x, e.At, e.Name}) })
	case *Recv:
		return c.hoist(e.X, false, func(c Ctx, x Expr) Term {
			e := &Recv{At: e.At, X: x, Range: e.Range, Leaves: e.Leaves, Chosen: e.Chosen}
			if top {
				return then(c, e)
			}
			return c.receiveOne(e, func(c Ctx, t Term, ty Value) Term {
				return then(c, &Known{e.At, eval(c.Env, t), ty})
			})
		})
	case *Not:
		return c.hoist(e.X, false, func(c Ctx, x Expr) Term { return then(c, &Not{e.At, x}) })
	case *Unary:
		return c.hoist(e.X, false, func(c Ctx, x Expr) Term { return then(c, &Unary{e.At, e.Op, x}) })
	case *Deref:
		return c.hoist(e.X, false, func(c Ctx, x Expr) Term { return then(c, &Deref{e.At, x}) })
	case *Part:
		return c.hoist(e.X, false, func(c Ctx, x Expr) Term {
			return c.hoistAll([]Expr{e.From, e.To, e.Max}, func(c Ctx, es []Expr) Term { return then(c, &Part{x, e.At, es[0], es[1], es[2]}) })
		})
	case *AddressOf:
		return c.hoist(e.X, false, func(c Ctx, x Expr) Term { return then(c, &AddressOf{e.At, x}) })
	case *StructLit:
		return c.hoistAll(e.Values, func(c Ctx, es []Expr) Term { return then(c, &StructLit{e.Type, e.Names, es, e.End}) })
	case *SliceLit:
		return c.hoistAll(e.Vals, func(c Ctx, es []Expr) Term { return then(c, &SliceLit{e.Type, es, e.Ty}) })
	case *MapLit:
		var all []Expr // in the order in which they run
		for i := range e.Keys {
			all = append(all, e.Keys[i], e.Vals[i])
		}
		return c.hoistAll(all, func(c Ctx, es []Expr) Term {
			lit := &MapLit{Type: e.Type}
			for i := 0; i < len(es); i += 2 {
				lit.Keys, lit.Vals = append(lit.Keys, es[i]), append(lit.Vals, es[i+1])
			}
			return then(c, lit)
		})
	case *Binary:
		if xs := c.nilSlice(e); xs != nil {
			return c.isNil(e, xs, then)
		}
		and := e.Op == token.LAND
		return c.hoist(e.L, false, func(c Ctx, l Expr) Term {
			if !and && e.Op != token.LOR {
				return c.hoist(e.R, false, func(c Ctx, r Expr) Term { return then(c, &Binary{e.At, e.Op, l, r}) })
			}
			v := eval(c.Env, c.check(l, vBool))
			right := c.assume(v, and)
			if !right.hoists(e.R) {
				return then(c, &Binary{e.At, e.Op, l, e.R})
			}
			right.hoist(e.R, false, then)
			then(c.assume(v, !and), &Known{e.At, VLit{!and}, vBool})
			return done
		})
	case *Call:
		if s, ok := e.Fn.(*Sel); ok && c.hoists(s.X) {
			return c.hoist(s.X, false, func(c Ctx, x Expr) Term {
				return c.hoist(&Call{&Sel{x, s.At, s.Name}, e.Args, e.Bracket, e.End, e.Spread}, top, then)
			})
		}
		if f, ok := e.Fn.(*Call); ok && c.hoists(f) {
			return c.hoist(f, false, func(c Ctx, f Expr) Term {
				return c.hoist(&Call{f, e.Args, e.Bracket, e.End, e.Spread}, top, then)
			})
		}
		return c.hoistAll(e.Args, func(c Ctx, args []Expr) Term {
			e := &Call{e.Fn, args, e.Bracket, e.End, e.Spread}
			if call, ty := c.makesChan(e); call != nil && !top {
				return c.makeChan(call, ty, func(c Ctx, t Term, ty Value) Term {
					return then(c, &Known{e.Pos(), eval(c.Env, t), ty})
				})
			}
			if c.builtinCall(e, "cap") != nil {
				return c.capCall(e, then)
			}
			g, id, _ := c.callee(e)
			if g == nil || top {
				return then(c, e)
			}
			if g.changes() {
				c.misplaced(id)
			}
			return c.effect(e, nil, func(c Ctx, t Term, ty Value) Term {
				if equal(c.level(), ty, noResult) {
					fail(e.Pos(), "this has no result")
				}
				return then(c, &Known{e.Pos(), eval(c.Env, t), ty})
			})
		})
	}
	panic("hoist")
}

func (c Ctx) hoistAll(es []Expr, then func(Ctx, []Expr) Term) Term {
	var from func(c Ctx, i int, out []Expr) Term
	from = func(c Ctx, i int, out []Expr) Term {
		if i == len(es) {
			return then(c, out)
		}
		out = out[:i:i]
		return c.hoist(es[i], false, func(c Ctx, e Expr) Term { return from(c, i+1, append(out, e)) })
	}
	return from(c, 0, nil)
}

// changes reports whether a checked func may change memory that the caller has.
func (g *Global) changes() bool {
	found := false
	for _, e := range g.Decl.Requires {
		visit(e, func(n any) {
			if id, ok := n.(*Ident); ok && id.Name == "owns" {
				found = true
			}
		})
	}
	return found
}

// capCall handles cap(xs). All that is known is that it's at least the length. It
// isn't part of the value of a slice, because slices that are equal can differ in it.
func (c Ctx) capCall(e *Call, then func(Ctx, Expr) Term) Term {
	if len(e.Args) != 1 {
		fail(e.Pos(), "cap needs one argument")
	}
	in := c
	in.Named = true
	t, ty := in.peek(e.Args[0])
	xs := eval(c.Env, t)
	if isChan(ty) { // it always gives the same
		n := prim(opaque+"cap", xs)
		return then(c.assume(prim("<=", VLit{int64(0)}, n), true), &Known{e.Pos(), n, vInt})
	}
	if !isSlice(ty) {
		fail(e.Args[0].Pos(), "cap needs a slice or a channel, but this has type %s", c.show(ty))
	}
	c = c.hidden("cap("+c.show(xs)+")", vInt)
	v := c.Env[c.level()-1]
	return then(c.assume(prim("<=", prim("len", xs), v), true), &Known{e.Pos(), v, vInt})
}

// nilSlice recognises xs == nil for a slice, and returns what xs is.
func (c Ctx) nilSlice(e *Binary) Expr {
	if e.Op != token.EQL && e.Op != token.NEQ || c.Spec || c.lookup("nil") >= 0 {
		return nil
	}
	xs := e.L
	if isNil(xs) {
		xs = e.R
	} else if !isNil(e.R) {
		return nil
	}
	c.Uses = nil
	var ty Value
	if try(func() { _, ty = c.peek(xs) }) != nil || !isSlice(ty) {
		return nil
	}
	return xs
}

// isNil handles xs == nil. In the theory, nil is an empty slice like any other. So the
// answer could be anything, except that a slice with elements isn't nil.
func (c Ctx) isNil(e *Binary, x Expr, then func(Ctx, Expr) Term) Term {
	t, _ := c.peek(x)
	xs := eval(c.Env, t)
	c = c.hidden(c.show(xs)+" is nil", vBool)
	b := c.Env[c.level()-1]
	c = c.assume(implies(b, prim("==", prim("len", xs), VLit{int64(0)})), true)
	if e.Op == token.NEQ {
		b = negate(b)
	}
	return then(c, &Known{e.Pos(), b, vBool})
}

// ---- Two possibilities

// A split asks for a proof to look at two cases. It's thrown where memory can't be
// found because a pointer is one of several, as after
//
//	ensures result == l.active || result == l.history
//
// The statement that is being checked then starts again, once for each case.
type split struct {
	cond Value
	err  *Error // what to report if that is impossible
}

// orSplit runs f. If that throws a split, it runs it again with the condition true,
// and once more with it false.
func (c Ctx) orSplit(f func(Ctx) Term) (out Term) {
	var s *split
	func() {
		defer func() {
			if r := recover(); r != nil {
				var ok bool
				if s, ok = r.(*split); !ok {
					panic(r)
				}
			}
		}()
		out = f(c)
	}()
	if s == nil {
		return out
	}
	if !c.knows(s.cond) {
		panic(s.err)
	}
	c.assume(s.cond, true).orSplit(f)
	c.assume(s.cond, false).orSplit(f)
	return done
}

// knows reports whether a value only uses variables that are there already.
func (c Ctx) knows(v Value) bool {
	all := func(vs []Value) bool {
		for _, v := range vs {
			if !c.knows(v) {
				return false
			}
		}
		return true
	}
	switch v := v.(type) {
	case VVar:
		return v.Level < c.level()
	case VLit, VData:
		return true
	case VPrim:
		return all(v.Args)
	case VCon:
		return all(v.Args)
	case VElim:
		return v.D.Struct && c.knows(v.X)
	case VIf:
		return c.knows(v.Cond) && c.knows(v.Then) && c.knows(v.Else)
	}
	return false
}

// splitOr throws a split on cond, unless that wouldn't help. Then it reports err.
func (c Ctx) splitOr(cond Value, err *Error) {
	if c.proves(cond) || c.proves(negate(cond)) {
		panic(err)
	}
	panic(&split{cond, err})
}
