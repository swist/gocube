package main

// bounds.go: type parameters that can do more than any, as in [T comparable].
//
// The type of such a T is any with a bound, and whoever gives T has to meet that. With
// comparable, == is what it is in a contract: the same value. So a type with a float in it
// won't do, where a value can differ from itself. With cmp.Ordered floats are fine, and then
// nothing is known about ==, < and the others until T is.

import "go/token"

const (
	comparable = "comparable"
	ordered    = "cmp.Ordered"
)

// univ is any, or what any itself has as its type.
type univ struct {
	Level int    // any is level 0; its own type is level 1
	Bound string // what a type has to be, see boundOf
}

// boundOf recognises a constraint. It's empty for any other type.
func boundOf(e Expr) string {
	switch e := e.(type) {
	case *Ident:
		if e.Name == comparable {
			return comparable
		}
		if e.Name == aStruct {
			return aStruct
		}
	case *Sel:
		if x, ok := e.X.(*Ident); ok && x.Name+"."+e.Name == ordered {
			return ordered
		}
	}
	return ""
}

// bound gives what is known of a type parameter.
func (c Ctx) bound(ty Value) string {
	if v, ok := ty.(VVar); ok {
		for i := len(c.Locals) - 1; i >= 0; i-- {
			if x, ok := c.Env[i].(VVar); ok && x.Level == v.Level {
				u, _ := c.Locals[i].Type.(VUniv)
				return u.Bound
			}
		}
	}
	return ""
}

// fulfilsBound checks that a type can be used for a parameter with a bound.
func (c Ctx) fulfilsBound(at token.Pos, ty Value, bound string) {
	if bound == "" || c.bound(ty) == bound || bound == comparable && c.bound(ty) == aStruct {
		return
	}
	if bound == aStruct {
		if why := c.whyNoFields(ty); why != "" {
			fail(at, "%s can't be used where this needs a struct: %s", c.show(ty), why)
		}
		return
	}
	p, prim := ty.(VPrim)
	if bound == ordered {
		if prim && (isNum(p) || isFloat(p) || isString(p)) {
			return
		}
		fail(at, "%s has no order, and this needs %s", c.show(ty), bound)
	}
	why := ""
	if _, isVar := ty.(VVar); isVar {
		why = "it's only known to be " + orElse(c.bound(ty), "any")
	} else if isIface(ty) {
		why = "== on two interfaces can panic"
	} else if !c.Checker.comparable(ty) {
		why = "it has a slice, a map, a func or a float in it. A float can differ from itself"
	}
	if why != "" {
		fail(at, "%s can't be used where this needs a comparable type here: %s", c.show(ty), why)
	}
}

func isVar(ty Value) bool { _, ok := ty.(VVar); return ok }

func orElse(s, other string) string {
	if s == "" {
		return other
	}
	return s
}

// boundPrim computes less and equal, which are < and == for a T with an order, once T is known.
func boundPrim(op string, args []Value) Value {
	if op != "less" && op != "equal" {
		return nil
	}
	ty, ok := args[0].(VPrim)
	l, r := args[1], args[2]
	switch {
	case !ok:
	case isString(ty) && op == "less":
		return prim(opaque+"less", l, r)
	case isString(ty):
		return prim("same", l, r)
	case isFloat(ty) && op == "less":
		return prim("f<", l, r)
	case isFloat(ty):
		return prim("f==", l, r)
	case isUnsigned(ty) && op == "less":
		return prim("u<", l, r)
	case isNum(ty) && op == "less":
		return prim("<", l, r)
	case isNum(ty):
		return prim("==", l, r)
	}
	return VPrim{Op: op, Args: args}
}

// boundOrder handles < and the others for a type parameter.
func (c Ctx) boundOrder(e *Binary, l, r Term, ty Value) (Term, Value) {
	if c.bound(ty) != ordered {
		fail(e.At, "%s doesn't work on a %s, unless it's declared as [%s cmp.Ordered]", e.Op, c.show(ty), c.show(ty))
	}
	t := c.quote(ty)
	less := func(x, y Term) Term { return TPrim{Op: "less", Args: []Term{t, x, y}} }
	switch e.Op {
	case token.LSS:
		return less(l, r), vBool
	case token.GTR:
		return less(r, l), vBool
	case token.GEQ, token.LEQ: // a float that isn't a number is neither less nor equal
		if e.Op == token.GEQ {
			l, r = r, l
		}
		return TIf{less(l, r), TLit{true}, TPrim{Op: "equal", Args: []Term{t, l, r}}}, vBool
	}
	fail(e.At, "%s doesn't work on a %s here", e.Op, c.show(ty))
	return nil, nil
}
