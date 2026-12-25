package main

// numbers.go: uint, int32, uint32 and the like.
//
// Inside, all of them are ints with the same bits. So uint(x) and int(x) change
// nothing, and + - * are what they are for int, because those only look at the bits.
// What differs is how two of them compare, and how they divide. A type with fewer
// bits also cuts off the result each time.
//
// int64 and uint64 are missing, because an int doesn't have that many bits on every
// machine, and a proof has to hold on all of them.

import (
	"go/token"
	"strings"
)

// limits gives the smallest and the largest value. An int and a uint have as many bits
// as the machine likes, so they have none here.
var limits = map[string][2]int64{
	"int": {}, "uint": {},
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
	return TPrim{cutTo + ty.(VPrim).Op, []Term{t}}
}

// number is infer for something that has to be a number.
func (c Ctx) number(e Expr) (Term, Value) {
	c.Need = vInt
	t, ty := c.infer(e)
	c.Need = nil
	if t, ty = c.instantiate(e, t, ty, vInt); !isNum(ty) {
		c.fits(e, ty, vInt)
	}
	return t, ty
}

// numbers checks two numbers that must have the same type. A literal takes that of
// the other one.
func (c Ctx) numbers(x, y Expr) (Term, Term, Value) {
	if _, literal := x.(*Num); literal {
		if _, both := y.(*Num); !both {
			r, ty := c.number(y)
			return c.check(x, ty), r, ty
		}
	}
	l, ty := c.number(x)
	return l, c.check(y, ty), ty
}

// index checks an int or a uint. As an int, a uint that is too big is negative.
func (c Ctx) index(e Expr) Term {
	t, _ := c.number(e)
	return t
}

// literalFits checks that n is a value of type ty.
func literalFits(e *Num, ty Value) {
	name := ty.(VPrim).Op
	low, high := limits[name][0], limits[name][1]
	switch {
	case name == "int":
		return
	case isUnsigned(ty):
		high = min(high, 1<<31-1)
		if name == "uint" {
			high = 1<<31 - 1
		}
	}
	if e.N < low || e.N > high {
		fail(e.At, "%d doesn't fit in %s here, only %d up to %d", e.N, name, low, high)
	}
}

// arithmetic gives l op r for numbers of type ty.
func arithmetic(op token.Token, l, r Term, ty Value) Term {
	name := op.String()
	if (op == token.QUO || op == token.REM) && isUnsigned(ty) {
		name = "u" + name
	}
	return cut(ty, TPrim{name, []Term{l, r}})
}

// compare gives l op r, where op is < or <=.
func compare(op string, l, r Term, ty Value) Term {
	if isUnsigned(ty) {
		op = "u" + op
	}
	return TPrim{op, []Term{l, r}}
}

// convert handles T(x) for a number x.
func (c Ctx) convert(e Expr, ty Value) Term {
	if _, literal := e.(*Num); literal {
		return c.check(e, ty)
	}
	t, from := c.number(e)
	if equal(c.level(), from, ty) {
		return t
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
	case "-", "/", "%", "u/", "u%":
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
		round := func(n int64) Value { return prim("==", v, VPrim{"+", []Value{x, VLit{n}}}) }
		return both(prim("<=", low, v), prim("<=", v, high), choose(prim("<=", low, x),
			func() Value {
				return choose(prim("<=", x, high), func() Value { return prim("==", v, x) },
					func() Value { return implies(prim("<=", x, VLit{limits[name][1] + size}), round(-size)) })
			},
			func() Value { return implies(prim("<=", VLit{limits[name][0] - size}, x), round(size)) }))
	}
	x, y := v.Args[0], v.Args[1]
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
