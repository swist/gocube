package main

import (
	"go/token"
	"reflect"
	"slices"
	"strings"
)

// univalence.go: paths between types.
//
// PathFromConversion(A, B, there, back, thereAndBack, backAndThere) is a path
// from A to B, given two functions that undo each other. Papers call it ua, and
// the types on the way V-types. Moving a value along the path runs `there`, and
// moving it the other way runs `back`.

// TConv is the type at Dim on that path: A at 0, B at 1.
type TConv struct {
	Dim, A, B, There, Back, ThereBack, BackThere Term
	Names                                        *convNames // for Go, see convert.go
}

type VConv struct { // Dim is a variable
	Dim, A, B, There, Back, ThereBack, BackThere Value
	Names                                        *convNames
}

// A value of that type is a value of B, which where Dim is 0 also comes from
// some A: a pair of an A and a B, with there(A) = B at 0. Out gives the B.
type (
	TIn  struct{ Dim, A, B Term }
	VIn  struct{ Dim, A, B Value }
	TOut struct{ Dim, X, There Term }
	VOut struct{ Dim, X, There Value }
)

func conv(v VConv) Value {
	if end, ok := v.Dim.(VEnd); ok {
		if end.One {
			return v.B
		}
		return v.A
	}
	return v
}

func into(dim, a, b Value) Value {
	if end, ok := dim.(VEnd); ok {
		if end.One {
			return b
		}
		return a
	}
	return VIn{dim, a, b}
}

func out(dim, x, there Value) Value {
	if end, ok := dim.(VEnd); ok {
		if end.One {
			return x
		}
		return apply(there, x)
	}
	if in, ok := x.(VIn); ok && sameDim(in.Dim, dim) {
		return in.B
	}
	return VOut{dim, x, there}
}

// atZero is what x is where Dim is 0.
func atZero(dim, x Value) Value {
	if in, ok := x.(VIn); ok && sameDim(in.Dim, dim) {
		return in.A
	}
	return x
}

var none, all Value = VEnd{false}, VEnd{true}

func along(f func(Value) Value) Value { return VLam{"i", f} }

// coeConv is coe where the type at the unknown point z of the line is shape.
func coeConv(line Value, z VVar, shape VConv, from, to, x Value) Value {
	at := func(part Value) Value { // a part of shape, as a line
		return along(func(j Value) Value { return replaceDim(part, z, j) })
	}
	b := at(shape.B)

	if !sameDim(shape.Dim, z) {
		// The line crosses the conversion. Move the A and the B side by side,
		// with walls that keep them matching.
		a := at(shape.A)
		x0 := atZero(shape.Dim, x)
		there := func(j Value) Value { return replaceDim(shape.There, z, j) }
		moved := composeAlong(b, from, to, out(shape.Dim, x, there(from)), []VSide{
			{shape.Dim, none, along(func(j Value) Value { return apply(there(j), coe(a, from, j, x0)) })},
			{shape.Dim, all, along(func(j Value) Value { return coe(b, from, j, x) })},
		})
		return into(shape.Dim, coe(a, from, to, x0), moved)
	}

	// The line goes along the conversion, so this is where it runs.
	start, ok := from.(VEnd)
	if !ok {
		return VCoe{line, from, to, x}
	}
	if !start.One {
		there := replaceDim(shape.There, z, none)
		return into(to, x, coe(b, none, to, apply(there, x)))
	}
	// Coming back gives an A, but there(back(x)) is only connected to x by a
	// path. The box moves the B along that path.
	moved := coe(b, all, to, x)
	back := apply(replaceDim(shape.Back, z, to), moved)
	path := apply(replaceDim(shape.BackThere, z, to), moved)
	round := apply(replaceDim(shape.There, z, to), back)
	return into(to, back, compose(apply(b, to), all, none, moved, []VSide{
		{to, none, along(func(j Value) Value { return walk(path, round, moved, j) })},
		{to, all, along(func(Value) Value { return moved })},
	}))
}

// composeConv is compose at such a type: once for A, once for B.
func composeConv(t VConv, from, to, cap Value, sides []VSide) Value {
	zero := make([]VSide, len(sides))
	outs := make([]VSide, len(sides))
	for i, s := range sides {
		zero[i] = VSide{s.L, s.R, along(func(j Value) Value { return atZero(t.Dim, apply(s.Tube, j)) })}
		outs[i] = VSide{s.L, s.R, along(func(j Value) Value { return out(t.Dim, apply(s.Tube, j), t.There) })}
	}
	a := func(j Value) Value { return compose(t.A, from, j, atZero(t.Dim, cap), zero) }
	b := func(j Value) Value { return compose(t.B, from, j, cap, sides) }
	return into(t.Dim, a(to), compose(t.B, from, to, out(t.Dim, cap, t.There), append(outs,
		VSide{t.Dim, none, along(func(j Value) Value { return apply(t.There, a(j)) })},
		VSide{t.Dim, all, along(b)})))
}

// coeJoined is coe along a path between types that was made by CloseBox with a
// wall at each end:
//
//	L(to) - - - - R(to)
//	  |             |
//	  L             R
//	  |             |
//	L(from) ----- R(from)      the cap
//
// Go down one wall, across the cap, and up the other wall.
func coeJoined(line Value, z VVar, box VComp, from, to, x Value) Value {
	a, ok1 := from.(VEnd)
	_, ok2 := to.(VEnd)
	first, across, second, ok := joinedParts(z, box, !a.One)
	if !ok || !ok1 || !ok2 {
		return VCoe{line, from, to, x}
	}
	return coe(second, box.From, box.To, coe(across, from, to, coe(first, box.To, box.From, x)))
}

// joinedParts gives the three parts of such a path, in the order in which to go along them:
// the wall to go down, the cap, and the wall to go up. z goes from 0 to 1 if up is set.
func joinedParts(z VVar, box VComp, up bool) (first, across, second Value, ok bool) {
	if _, ok := box.Type.(VUniv); !ok || len(box.Sides) != 2 || sameDim(box.From, z) || sameDim(box.To, z) {
		return nil, nil, nil, false
	}
	var walls [2]Value // at 0 and at 1
	for _, s := range box.Sides {
		end, ok := s.R.(VEnd)
		if !ok || !sameDim(s.L, z) {
			if end, ok = s.L.(VEnd); !ok || !sameDim(s.R, z) {
				return nil, nil, nil, false
			}
		}
		k := 0
		if end.One {
			k = 1
		}
		walls[k] = replaceDim(s.Tube, z, end)
	}
	if walls[0] == nil || walls[1] == nil {
		return nil, nil, nil, false
	}
	if !up {
		walls[0], walls[1] = walls[1], walls[0]
	}
	return walls[0], along(func(j Value) Value { return replaceDim(box.Cap, z, j) }), walls[1], true
}

// replaceDim puts another value in place of the unknown dimension z. Reading v
// back as a term leaves z as its only variable, and evaluating that fills it in.
func replaceDim(v Value, z VVar, to Value) Value {
	saved := replacing
	defer func() { replacing = saved }()
	// Bound variables need levels above all others in use, even when nested.
	replacing.z = z.Level
	replacing.base += 1 << 32
	return eval(Env{to}, quote(replacing.base, v))
}

var replacing = struct{ z, base int }{base: 1 << 32}

// quoteVar reads back a variable. n is the number of variables in scope.
func quoteVar(n int, v VVar) Term {
	if n < replacing.base || replacing.base == 1<<32 {
		return TVar{n - 1 - v.Level}
	}
	switch {
	case v.Level == replacing.z:
		return TVar{n - replacing.base}
	case v.Level < replacing.base:
		return TRef{v} // not ours: leave it as it is
	}
	return TVar{n - 1 - v.Level}
}

// ---- Equality

func equalConv(level int, a, b VConv) bool {
	return equalAll(level,
		[]Value{a.Dim, a.A, a.B, a.There, a.Back, a.ThereBack, a.BackThere},
		[]Value{b.Dim, b.A, b.B, b.There, b.Back, b.ThereBack, b.BackThere})
}

// equalIn compares a with x, which may be anything of the same type.
func equalIn(level int, a VIn, x Value) bool {
	if b, ok := x.(VIn); ok {
		return sameDim(a.Dim, b.Dim) && equal(level, a.A, b.A) && equal(level, a.B, b.B)
	}
	o, ok := a.B.(VOut) // taking x apart and putting it together again
	return ok && sameDim(o.Dim, a.Dim) && equal(level, o.X, x) && equal(level, a.A, x)
}

// ---- Checking

func (c Ctx) conversion(e *Call) (Term, Value) {
	if len(e.Args) != 6 {
		fail(e.Pos(), "PathFromConversion needs two types, there, back, and two proofs that they undo each other")
	}
	arg := func(i int, want Value) (Term, Value) {
		t := c.check(e.Args[i], want)
		return t, eval(c.Env, t)
	}
	a, av := arg(0, VUniv{Level: 0})
	b, bv := arg(1, VUniv{Level: 0})
	to := func(x, y Value) Value { return VPi{"x", x, func(Value) Value { return y }} }
	there, tv := arg(2, to(av, bv))
	back, kv := arg(3, to(bv, av))
	names := &convNames{}
	names.there, names.whyThere = c.goName(e.Args[2])
	names.back, names.whyBack = c.goName(e.Args[3])
	undo := func(t, f, g Value) Value {
		return VPi{"x", t, func(x Value) Value { return VPath{t, apply(g, apply(f, x)), x} }}
	}
	thereBack, _ := arg(4, undo(av, tv, kv))
	backThere, _ := arg(5, undo(bv, kv, tv))
	for _, way := range []struct {
		ty, first, second Value
		at                Expr
	}{{av, tv, kv, e.Args[2]}, {bv, kv, tv, e.Args[3]}} {
		x := c.bind("x", way.ty)
		v := x.Env[c.level()]
		x.losesUnseen(way.at.Pos(), way.ty, apply(way.second, apply(way.first, v)), v, nil)
	}
	return TConvPath{TConv{nil, a, b, there, back, thereBack, backThere, names}}, VPath{VUniv{Level: 0}, av, bv}
}

// losesUnseen makes sure that a round trip from x to v doesn't lose a field that the checker never
// heard of. The checker knows a struct from elsewhere only by the fields that the file mentions, if
// the others can't matter to a proof. To a conversion they do matter. So such a struct has to come
// through in one piece.
func (c Ctx) losesUnseen(at token.Pos, ty, v, x Value, inside []*Data) {
	if !c.unseen(ty, nil) {
		return
	}
	if v, ok := v.(VIf); ok {
		c.losesUnseen(at, ty, v.Then, x, inside)
		c.losesUnseen(at, ty, v.Else, x, inside)
		return
	}
	// Not equal: for that, a struct is the same as one made from the fields that it knows.
	if reflect.DeepEqual(quote(c.level(), v), quote(c.level(), x)) {
		return
	}
	switch t := ty.(type) {
	case VData:
		if !t.D.Struct || t.D.Partial || slices.Contains(inside, t.D) {
			break
		}
		inside = append(slices.Clone(inside), t.D)
		for i, f := range t.D.Cons[0].Fields {
			c.losesUnseen(at, eval(t.Args, f), structField(t.D, t.Args, i, v), structField(t.D, t.Args, i, x), inside)
		}
		return
	case VPrim:
		if t.Op == "[]" {
			c = c.bind("i", vInt)
			i := c.Env[c.level()-1]
			c.losesUnseen(at, t.Args[0], prim("at", v, i), prim("at", x, i), inside)
			return
		}
	}
	what := c.show(ty)
	if d, ok := ty.(VData); ok && d.D.Partial {
		what = d.D.others()
	} else {
		what = "there are structs with other fields in " + what
	}
	fail(at, "this may lose something, because %s. Convert those too, or keep the whole struct", what)
}

// others says which fields of a struct the checker leaves out.
func (d *Data) others() string {
	if len(d.Missing) == 0 {
		return d.Name + " may have fields that the checker doesn't know"
	}
	return d.Name + " has " + plural(len(d.Missing), "field") + " that this file doesn't mention, or that the checker can't follow: " + strings.Join(d.Missing, ", ")
}

// unseen reports whether a value of type ty can have a field that the checker never heard of.
func (c Ctx) unseen(ty Value, inside []*Data) bool {
	switch t := ty.(type) {
	case VPrim:
		return slices.ContainsFunc(t.Args, func(a Value) bool {
			return !isPointer(t) && c.unseen(a, inside) // a pointer is only an address
		})
	case VPi:
		x := c.bind(t.Name, t.Dom)
		return c.unseen(t.Dom, inside) || x.unseen(t.Cod(x.Env[c.level()]), inside)
	case VData:
		if t.D.Partial {
			return true
		}
		if slices.Contains(inside, t.D) {
			return false
		}
		inside = append(inside, t.D)
		for _, con := range t.D.Cons {
			for _, f := range con.Fields {
				if c.unseen(eval(append(slices.Clone(t.Args), make([]Value, len(con.Fields))...), f), inside) {
					return true
				}
			}
		}
	}
	return false
}

// TConvPath is the whole path. The Dim in it isn't used.
type TConvPath struct{ T TConv }

func (t TConv) eval(env Env, dim Value) VConv {
	return VConv{dim, eval(env, t.A), eval(env, t.B), eval(env, t.There), eval(env, t.Back),
		eval(env, t.ThereBack), eval(env, t.BackThere), t.Names}
}

func (v VConv) quote(n int) TConv {
	return TConv{quote(n, v.Dim), quote(n, v.A), quote(n, v.B), quote(n, v.There), quote(n, v.Back),
		quote(n, v.ThereBack), quote(n, v.BackThere), v.Names}
}
