package main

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
	return TConvPath{TConv{nil, a, b, there, back, thereBack, backThere, names}}, VPath{VUniv{Level: 0}, av, bv}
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
