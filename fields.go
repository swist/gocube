package main

// fields.go: for each field of a struct, in proofs.
//
//	proof Differ[A comparable](a, b A) int { if a == b { return 0 }; return 1 }
//	proof Distance[T struct](a, b T) int   { return SumFields(Differ, a, b) }
//
// SumFields(f, a, b) is f(a.X, b.X) + f(a.Y, b.Y) + ..., with one term for each field. The fields have
// different types, so f has to work for all of them. The sum is only known once T is.
//
// T can't be any, and that isn't only because an int has no fields. Two types can be equal, by a
// PathFromConversion, and have a different number of fields. So this asks how a type is written down, and a func of
// any may not ask that: it would give equal types a different sum, and then 1 == 2. struct is a bound that no
// type on the way of such a path has, so nothing can be moved along it here.
//
// Proofs only: Go has no such loop.

import "go/token"

const aStruct = "struct"

const sumFields = "sumFields" // its arguments are T, f and the structs

// whyNoFields says why a type isn't good enough for a T struct. It's empty if it is.
func (c Ctx) whyNoFields(ty Value) string {
	if c.bound(ty) == aStruct {
		return ""
	}
	d, ok := ty.(VData)
	switch {
	case isVar(ty):
		return "it's only known to be " + orElse(c.bound(ty), "any")
	case !ok || !d.D.Struct:
		return "it isn't one. Nor is a type that is only equal to one"
	case d.D.Partial:
		return "it's from elsewhere, and may have fields that nobody here has heard of"
	case !c.Checker.comparable(ty):
		return "it has a field with a slice, a map, a func or a float in it, which can't be compared"
	}
	return ""
}

func (c Ctx) sumFields(e *Call) (Term, Value) {
	if len(e.Args) < 2 || e.Bracket {
		fail(e.Pos(), "SumFields needs a func and at least one struct, as in SumFields(Differ, have, want)")
	}
	// The func may ask that its type is comparable, because those of the fields are.
	_, got := c.infer(e.Args[0])
	pi, _ := got.(VPi)
	u, ok := pi.Dom.(VUniv)
	if !ok || u.Level > 0 || u.Bound != "" && u.Bound != comparable {
		fail(e.Args[0].Pos(), "SumFields needs a func for fields of any type, as in  proof Differ[A comparable](a, b A) int")
	}
	xs := e.Args[1:]
	t, ty := c.infer(xs[0])
	if why := c.whyNoFields(ty); why != "" {
		fail(xs[0].Pos(), "%s can't be used where this needs a struct: %s", c.show(ty), why)
	}
	want := VPi{"A", u, func(a Value) Value {
		out := Value(vInt)
		for range xs {
			rest := out
			out = VPi{"x", a, func(Value) Value { return rest }}
		}
		return out
	}}
	args := []Term{c.quote(ty), c.check(e.Args[0], want), t}
	for _, x := range xs[1:] {
		args = append(args, c.check(x, ty))
	}
	return TPrim{Op: sumFields, Args: args}, vInt
}

// sumOf adds up the fields, if it's known which there are.
func sumOf(args []Value) Value {
	d, ok := args[0].(VData)
	if !ok {
		return VPrim{Op: sumFields, Args: args}
	}
	var sum Value = VLit{int64(0)}
	for k, f := range d.D.Cons[0].Fields {
		term := apply(args[1], eval(d.Args, f))
		for _, x := range args[2:] {
			term = apply(term, structField(d.D, d.Args, k, x))
		}
		if k == 0 {
			sum = term
		} else {
			sum = prim("+", sum, term)
		}
	}
	return sum
}

// onlyInProofs refuses [T struct] for a func or a type that is kept, because Go has no such thing.
func onlyInProofs(d *Decl) {
	if d.Proof {
		return
	}
	for _, p := range d.TParams {
		if boundOf(p.Type) == aStruct {
			at := p.Type.Pos()
			if at == token.NoPos {
				at = d.At
			}
			fail(at, "[T struct] only works for a proof, because Go has no such constraint")
		}
	}
}
