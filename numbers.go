package main

// numbers.go: uint, int32, uint32 and the like.
//
// Inside, all of them are ints with the same bits. So uint(x) and int(x) change
// nothing, and + - * are what they are for int, because those only look at the bits.
// What differs is how two of them compare, and how they divide. A type with fewer
// bits also cuts off the result each time.
//
// A proof has to hold on every machine, whether an int has 32 bits or 64. But int64 and
// uint64 always have 64. A package that uses one of those is only proved for machines where
// an int has 64 bits too, and it doesn't compile for any other.

import (
	"go/token"
	"strings"
)

// limits gives the smallest and the largest value. An int and a uint have as many bits
// as the machine likes, so they have none here.
var limits = map[string][2]int64{
	"int": {}, "uint": {}, "int64": {}, "uint64": {},
	"int8": {-1 << 7, 1<<7 - 1}, "int16": {-1 << 15, 1<<15 - 1}, "int32": {-1 << 31, 1<<31 - 1},
	"uint8": {0, 1<<8 - 1}, "uint16": {0, 1<<16 - 1}, "uint32": {0, 1<<32 - 1},
}

func isNum(ty Value) bool {
	p, ok := ty.(VPrim)
	_, num := limits[p.Op]
	return ok && num && len(p.Args) == 0
}

func isUnsigned(ty Value) bool { return isNum(ty) && ty.(VPrim).Op[0] == 'u' }

// cutTo starts the name of the operation that cuts an int off to a smaller type.
const cutTo = "to "

// cuts reports whether a type has fewer bits than an int may have.
func cuts(ty Value) bool { return limits[ty.(VPrim).Op] != [2]int64{} }

// cut makes an int fit in the type ty.
func cut(ty Value, t Term) Term {
	if !cuts(ty) {
		return t
	}
	return TPrim{Op: cutTo + ty.(VPrim).Op, Args: []Term{t}}
}

// number is infer for something that has to be a number.
func (c Ctx) number(e Expr) (Term, Value) {
	c.Need = vInt
	t, ty := c.infer(e)
	c.Need = nil
	if t, ty = c.instantiate(e, t, ty, vInt); !isNum(ty) && !isFloat(ty) && !isComplex(ty) && !isString(ty) && c.bound(ty) == "" {
		c.fits(e, ty, vInt)
	}
	return t, ty
}

// numbers checks two numbers that must have the same type. A literal takes that of
// the other one.
func (c Ctx) numbers(x, y Expr) (Term, Term, Value) {
	if c.flexible(x) && !c.flexible(y) {
		r, ty := c.number(y)
		return c.check(x, ty), r, ty
	}
	l, ty := c.number(x)
	return l, c.check(y, ty), ty
}

// index checks an int or a uint. As an int, a uint that is too big is negative.
func (c Ctx) index(e Expr) Term {
	if c.flexible(e) {
		return c.check(e, vInt)
	}
	t, ty := c.number(e)
	if !isNum(ty) {
		c.fits(e, ty, vInt)
	}
	return t
}

// literalFits checks that n is a value of type ty.
func literalFits(e *Num, ty Value) {
	name := ty.(VPrim).Op
	low, high := limits[name][0], limits[name][1]
	switch {
	case name == "int" || name == "int64":
		return
	case isUnsigned(ty):
		high = min(high, 1<<31-1)
		if name == "uint" {
			high = 1<<31 - 1
		} else if name == "uint64" {
			high = 1<<63 - 1
		}
	}
	if e.N < low || e.N > high {
		fail(e.At, "%d doesn't fit in %s here, only %d up to %d", e.N, name, low, high)
	}
}

// arithmetic gives l op r for numbers of type ty.
func arithmetic(op token.Token, l, r Term, ty Value) Term {
	name := op.String()
	if (op == token.QUO || op == token.REM || op == token.SHR) && isUnsigned(ty) {
		name = "u" + name
	}
	return cut(ty, TPrim{Op: name, Args: []Term{l, r}})
}

// compare gives l op r, where op is < or <=.
func compare(op string, l, r Term, ty Value) Term {
	if isUnsigned(ty) {
		op = "u" + op
	}
	return TPrim{Op: op, Args: []Term{l, r}}
}

// convert handles T(x) for a number x.
func (c Ctx) convert(e Expr, ty Value) Term {
	if c.flexible(e) {
		return c.check(e, ty)
	}
	t, from := c.number(e)
	if equal(c.level(), from, ty) && !isFloat(ty) {
		return t
	}
	if isFloat(from) || isFloat(ty) {
		return c.toFloat(e.Pos(), t, from, ty)
	}
	if !isNum(from) {
		c.fits(e, from, ty)
	}
	return cut(ty, t)
}

// inRange says that x is a value of type ty. It is nil if that says nothing.
func inRange(ty, x Value) Value {
	if !isNum(ty) || !cuts(ty) {
		return nil
	}
	return prim("==", prim(cutTo+ty.(VPrim).Op, x), x)
}

// ---- For the prover

// unsigned writes a comparison of uints as one of ints: those that are negative as an
// int are above all others.
func unsigned(p VPrim) Value {
	x, y, op := p.Args[0], p.Args[1], p.Op[1:]
	zero := VLit{int64(0)}
	yes, no := func() Value { return VLit{true} }, func() Value { return VLit{false} }
	plain := func() Value { return prim(op, x, y) }
	return choose(prim("<=", zero, x),
		func() Value { return choose(prim("<=", zero, y), plain, yes) },
		func() Value { return choose(prim("<=", zero, y), no, plain) })
}

// hasRule reports whether there is something to know about the result of an operation.
func hasRule(op string) bool {
	switch op {
	case "-", "/", "%", "u/", "u%", "&", "|", "^", "&^", ">>", "u>>":
		return true
	}
	return strings.HasPrefix(op, cutTo)
}

func both(vs ...Value) Value {
	var all Value = VLit{true}
	for i := len(vs) - 1; i >= 0; i-- {
		rest := all
		all = choose(vs[i], func() Value { return rest }, func() Value { return VLit{false} })
	}
	return all
}

func implies(a, b Value) Value {
	return choose(a, func() Value { return b }, func() Value { return VLit{true} })
}

// rule says what is always true of v, which is the result of an operation. bits is the
// size of an int.
func rule(v VPrim, bits uint) Value {
	zero := VLit{int64(0)}
	if name, ok := strings.CutPrefix(v.Op, cutTo); ok {
		x := v.Args[0]
		low, high := VLit{limits[name][0]}, VLit{limits[name][1]}
		if bits == 32 && (name == "int32" || name == "uint32") {
			return prim("==", v, x) // it has all the bits
		}
		// If x is just too big or too small, it goes round once.
		size := limits[name][1] - limits[name][0] + 1
		round := func(n int64) Value { return prim("==", v, VPrim{Op: "+", Args: []Value{x, VLit{n}}}) }
		return both(prim("<=", low, v), prim("<=", v, high), choose(prim("<=", low, x),
			func() Value {
				return choose(prim("<=", x, high), func() Value { return prim("==", v, x) },
					func() Value { return implies(prim("<=", x, VLit{limits[name][1] + size}), round(-size)) })
			},
			func() Value { return implies(prim("<=", VLit{limits[name][0] - size}, x), round(size)) }))
	}
	x, y := v.Args[0], v.Args[1]
	if r := bitRule(v, x, y); r != nil {
		return r
	}
	switch v.Op {
	case "-":
		return differenceRule(v)
	case "/", "u/":
		return implies(both(prim("<=", zero, x), prim("<", zero, y)), both(prim("<=", zero, v), prim("<=", v, x)))
	case "u%":
		return implies(prim("<", zero, y), both(prim("<=", zero, v), prim("<", v, y), implies(prim("<=", zero, x), prim("<=", v, x))))
	}
	// The result of % is closer to 0 than y, and it has the sign of x.
	return both(
		implies(prim("<", zero, y), both(prim("<", v, y), prim("<", prim("-", zero, y), v))),
		implies(prim("<", y, zero), both(prim("<", y, v), prim("<", y, prim("-", zero, v)))),
		choose(prim("<=", zero, x),
			func() Value { return implies(negate(prim("==", y, zero)), both(prim("<=", zero, v), prim("<=", v, x))) },
			func() Value { return implies(negate(prim("==", y, zero)), both(prim("<=", x, v), prim("<=", v, zero))) }))
}

// ---- Bits

// bitwise works out x op y, if the answer is the same whatever the size of an int.
func bitwise(op string, x, y int64) (int64, bool) {
	switch op {
	case "&":
		return x & y, true
	case "|":
		return x | y, true
	case "^":
		return x ^ y, true
	case "&^":
		return x &^ y, true
	case ">>", "u>>":
		if y >= 0 && (op == ">>" || x >= 0) {
			return x >> min(y, 63), true
		}
	}
	return 0, false
}

// flexible reports whether e takes its type from what it's used with: a constant without
// a type, or one that is shifted.
func (c Ctx) flexible(e Expr) bool {
	if b, ok := e.(*Binary); ok && (b.Op == token.SHL || b.Op == token.SHR) {
		if _, constant := c.constant(e); !constant {
			return c.flexible(b.L)
		}
	}
	return c.untyped(e)
}

// shift gives l << r or l >> r, where l is a number of type ty.
func (c Ctx) shift(e *Binary, ty Value) Term {
	l := c.check(e.L, ty)
	if !isNum(ty) {
		fail(e.At, "%s needs an int, but this has type %s", e.Op, c.show(ty))
	}
	var r Term
	var by Value = vInt
	if c.flexible(e.R) {
		r = c.check(e.R, vInt)
	} else if r, by = c.number(e.R); !isNum(by) {
		c.fits(e.R, by, vInt)
	}
	n := eval(c.Env, r)
	if !isUnsigned(by) {
		c.mustProve(e.R.Pos(), "that this isn't negative", prim("<=", VLit{int64(0)}, n))
	}
	if k, ok := n.(VLit); ok && k.V.(int64) >= 0 && k.V.(int64) <= 30 && e.Op == token.SHL {
		return cut(ty, TPrim{Op: "*", Args: []Term{l, TLit{int64(1) << k.V.(int64)}}})
	}
	return arithmetic(e.Op, l, r, ty)
}

// bitRule says what is known about x op y. An int that isn't negative has a 0 as its first
// bit, and those keep their order whatever the size of an int.
func bitRule(v VPrim, x, y Value) Value {
	zero := VLit{int64(0)}
	upTo := func(top Value) Value { return both(prim("<=", zero, v), prim("<=", v, top)) }
	switch v.Op {
	case "&":
		return both(implies(prim("<=", zero, x), upTo(x)), implies(prim("<=", zero, y), upTo(y)))
	case "&^":
		return implies(prim("<=", zero, x), upTo(x))
	case "|":
		return implies(both(prim("<=", zero, x), prim("<=", zero, y)), both(prim("<=", x, v), prim("<=", y, v)))
	case "^":
		return implies(both(prim("<=", zero, x), prim("<=", zero, y)), prim("<=", zero, v))
	case ">>", "u>>":
		r := implies(prim("<=", zero, x), upTo(x))
		if k, ok := y.(VLit); ok && k.V.(int64) >= 0 && k.V.(int64) <= 30 {
			r = implies(prim("<=", zero, x), both(upTo(x), prim("==", v, prim("/", x, VLit{int64(1) << k.V.(int64)}))))
		}
		return r
	}
	return nil
}

// unary handles -x, +x and ^x.
func (c Ctx) unary(e *Unary) (Term, Value) {
	t, ty := c.number(e.X)
	switch {
	case e.Op == token.ADD:
		return t, ty
	case isNum(ty) && e.Op == token.SUB:
		return arithmetic(token.SUB, TLit{int64(0)}, t, ty), ty
	case isNum(ty): // all bits the other way: -1 - x
		return arithmetic(token.SUB, TLit{int64(-1)}, t, ty), ty
	case isFloat(ty) && e.Op == token.SUB:
		return TPrim{Op: "fneg", Args: []Term{t}}, ty
	case isComplex(ty) && e.Op == token.SUB:
		return TPrim{Op: "cneg", Args: []Term{t}}, ty
	}
	fail(e.At, "%s doesn't work on a %s", e.Op, c.show(ty))
	return nil, nil
}

// stringOrder handles < and the like for strings. Nothing is known about it, except that
// it's an order.
func (c Ctx) stringOrder(e *Binary, l, r Term) Term {
	if e.Op == token.GTR || e.Op == token.LEQ {
		l, r = r, l
	}
	less := TPrim{Op: opaque + "less", Args: []Term{l, r}}
	switch e.Op {
	case token.LSS, token.GTR:
		return less
	case token.LEQ, token.GEQ: // not the other way round
		return TIf{less, TLit{false}, TLit{true}}
	}
	fail(e.At, "%s doesn't work on strings", e.Op)
	return nil
}
