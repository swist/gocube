package main

// comp.go: composition, and types with paths in them.
//
// CloseBox(A, from, to, cap, When(i == 0, tube0), When(i == 1, tube1)) completes a
// box. The cap is one face, at `from`. Each tube is a wall standing on it, which
// only exists where its condition holds. The result is the face at `to`:
//
//	tube0(to) - - - - - tube1(to)      the result
//	    |                   |
//	  tube0               tube1        the walls, for from <= j <= to
//	    |                   |
//	tube0(from) ------ tube1(from)     the cap
//	  i = 0               i = 1

import "go/token"

// compose computes CloseBox by looking at the type, as coe does.
func compose(typ, from, to, cap Value, sides []VSide) Value {
	if sameDim(from, to) {
		return cap
	}
	var open []VSide
	for _, s := range sides {
		if sameDim(s.L, s.R) {
			return apply(s.Tube, to) // this wall is here, and the result is on it
		}
		_, l := s.L.(VEnd)
		_, r := s.R.(VEnd)
		if !l || !r { // else it's 0 == 1, so there's no such wall
			open = append(open, s)
		}
	}
	sides = open
	// each changes all the walls in the same way.
	each := func(f func(Value) Value) []VSide {
		out := make([]VSide, len(sides))
		for i, s := range sides {
			out[i] = VSide{s.L, s.R, VLam{"j", func(j Value) Value { return f(apply(s.Tube, j)) }}}
		}
		return out
	}

	switch t := typ.(type) {
	case VConv:
		return composeConv(t, from, to, cap, sides)

	case VPi: // for each argument separately
		return VLam{t.Name, func(x Value) Value {
			return compose(t.Cod(x), from, to, apply(cap, x), each(func(f Value) Value { return apply(f, x) }))
		}}

	case VPath: // for each point, with two more walls to keep the ends in place
		return VLam{"i", func(i Value) Value {
			at := func(p Value) Value { return walk(p, t.L, t.R, i) }
			still := func(v Value) Value { return VLam{"j", func(Value) Value { return v }} }
			return compose(t.Type, from, to, at(cap), append(each(at),
				VSide{i, VEnd{false}, still(t.L)}, VSide{i, VEnd{true}, still(t.R)}))
		}}

	case VPrim: // a known int or bool, with walls that are that same one
		if l, ok := cap.(VLit); ok {
			same := true
			for _, s := range sides {
				w, ok := apply(s.Tube, unknownDim()).(VLit)
				same = same && ok && w.V == l.V
			}
			if same {
				return cap
			}
		}

	case VData: // if all of it is Cons(...), compose the fields
		con, ok := cap.(VCon)
		if t.D.Paths || !ok {
			break
		}
		for _, s := range sides {
			w, is := apply(s.Tube, unknownDim()).(VCon)
			ok = ok && is && w.C == con.C
		}
		if ok {
			args := make([]Value, len(con.Args))
			for k, f := range con.C.Fields {
				args[k] = compose(eval(t.Args, f), from, to, con.Args[k],
					each(func(v Value) Value { return v.(VCon).Args[k] }))
			}
			return VCon{C: con.C, Args: args, Params: t.Args}
		}
	}
	return VComp{typ, from, to, cap, sides}
}

// composeAlong is compose where the type changes from from to to as well: carry
// everything to the type at the end, and compose there.
func composeAlong(line, from, to, cap Value, sides []VSide) Value {
	out := make([]VSide, len(sides))
	for i, s := range sides {
		out[i] = VSide{s.L, s.R, VLam{"j", func(j Value) Value { return coe(line, j, to, apply(s.Tube, j)) }}}
	}
	return compose(apply(line, to), from, to, coe(line, from, to, cap), out)
}

// coePath moves a path whose ends move too. The walls are what the ends do.
func coePath(line, from, to, p Value) Value {
	at := func(j Value) VPath { return apply(line, j).(VPath) }
	types := VLam{"j", func(j Value) Value { return at(j).Type }}
	left := VLam{"j", func(j Value) Value { return at(j).L }}
	right := VLam{"j", func(j Value) Value { return at(j).R }}
	start := at(from)
	return VLam{"i", func(i Value) Value {
		return composeAlong(types, from, to, walk(p, start.L, start.R, i),
			[]VSide{{i, VEnd{false}, left}, {i, VEnd{true}, right}})
	}}
}

// construct makes a value. At the end of a path constructor's path, the value
// is whatever the declaration says is there.
func construct(v VCon) Value {
	if v.C.Dims == 0 {
		return v
	}
	ty := eval(append(append(Env(nil), v.Params...), v.Args...), v.C.Path)
	for k, d := range v.Dims {
		p := ty.(VPath)
		ty = p.Type
		if _, ok := d.(VEnd); !ok {
			continue
		}
		out := walk(nil, p.L, p.R, d)
		for _, rest := range v.Dims[k+1:] {
			q := ty.(VPath)
			out, ty = walk(out, q.L, q.R, rest), q.Type
		}
		return out
	}
	return v
}

// elimComp is a switch on a CloseBox in a type with path constructors: take apart
// the cap and the walls, and compose the results.
func elimComp(e VElim, x VComp) Value {
	line := VLam{"j", func(j Value) Value {
		return apply(e.Motive, compose(x.Type, x.From, j, x.Cap, x.Sides))
	}}
	sides := make([]VSide, len(x.Sides))
	for i, s := range x.Sides {
		sides[i] = VSide{s.L, s.R, VLam{"j", func(j Value) Value { return elim(e, apply(s.Tube, j)) }}}
	}
	return composeAlong(line, x.From, x.To, elim(e, x.Cap), sides)
}

func equalComp(level int, a, b VComp) bool {
	if len(a.Sides) != len(b.Sides) || !equal(level, a.Type, b.Type) || !equal(level, a.From, b.From) ||
		!equal(level, a.To, b.To) || !equal(level, a.Cap, b.Cap) {
		return false
	}
	for i, s := range a.Sides {
		t := b.Sides[i]
		if !equal(level, s.L, t.L) || !equal(level, s.R, t.R) || !equal(level, s.Tube, t.Tube) {
			return false
		}
	}
	return true
}

// ---- Checking

// where gives the context in which two dimensions are equal, by putting one in
// place of the other everywhere. It returns false if they can't be equal.
func (c Ctx) where(l, r Value) (Ctx, bool) {
	if sameDim(l, r) {
		return c, true
	}
	lv, lok := l.(VVar)
	rv, rok := r.(VVar)
	if !lok && !rok {
		return c, false
	}
	if !lok || rok && rv.Level > lv.Level {
		lv, r = rv, l // replace the later of two variables
	}
	return c.replace(lv.Level, r), true
}

// replace puts a value in place of a variable, everywhere.
func (c Ctx) replace(level int, r Value) Ctx {
	n := c.level()
	env := make(Env, 0, n)
	locals := append([]Local(nil), c.Locals...)
	for i, v := range c.Env {
		if x, ok := v.(VVar); i == level {
			v = r
		} else if !ok || x.Level != i {
			v = eval(env, quote(i, v))
		}
		if locals[i].Type != nil {
			locals[i].Type = eval(env, quote(i, locals[i].Type))
		}
		env = append(env, v)
	}
	facts := make([]Fact, len(c.Facts))
	for i, f := range c.Facts {
		facts[i] = Fact{eval(env, quote(n, f.V)), f.Is, 0}
	}
	if c.Want != nil {
		c.Want = eval(env, quote(n, c.Want))
	}
	c.Env, c.Locals, c.Facts = env, locals, facts
	return c
}

func (c Ctx) comp(e *Call) (Term, Value) {
	if len(e.Args) < 4 {
		fail(e.Pos(), "CloseBox needs a type, from, to, a cap, and then its walls: When(i == 0, func(j Interval) A { ... })")
	}
	typ, _ := c.typ(e.Args[0])
	ty := eval(c.Env, typ)
	t := TComp{Type: typ, From: c.check(e.Args[1], VInterval{}), To: c.check(e.Args[2], VInterval{}), Cap: c.check(e.Args[3], ty)}

	for _, a := range e.Args[4:] {
		when, ok := a.(*Call)
		var cond *Binary
		if ok {
			if id, is := when.Fn.(*Ident); !is || id.Name != "When" || len(when.Args) != 2 {
				ok = false
			} else {
				cond, ok = when.Args[0].(*Binary)
			}
		}
		if !ok || cond.Op != token.EQL {
			fail(a.Pos(), "expected When(i == 0, func(j Interval) A { ... })")
		}
		s := TSide{L: c.check(cond.L, VInterval{}), R: c.check(cond.R, VInterval{})}
		in, ok := c.where(eval(c.Env, s.L), eval(c.Env, s.R))
		if !ok {
			fail(cond.Pos(), "this is never true")
		}
		// In here, the condition holds. The wall must stand on the cap.
		ty := eval(in.Env, typ)
		s.Tube = in.check(when.Args[1], VPi{"j", VInterval{}, func(Value) Value { return ty }})
		foot := apply(eval(in.Env, s.Tube), eval(in.Env, t.From))
		if cap := eval(in.Env, t.Cap); !equal(in.level(), foot, cap) {
			fail(when.Args[1].Pos(), "this wall doesn't stand on the cap\n    wall  %s\n    cap   %s", in.show(foot), in.show(cap))
		}
		// Where two walls meet, they must agree.
		for _, o := range t.Sides {
			both, ok := in.where(eval(in.Env, o.L), eval(in.Env, o.R))
			if !ok {
				continue
			}
			j := both.fresh("j")
			a, b := apply(eval(both.Env, s.Tube), j), apply(eval(both.Env, o.Tube), j)
			if !equal(both.level()+1, a, b) {
				fail(when.Pos(), "this wall doesn't meet an earlier one\n    this     %s\n    earlier  %s",
					both.bind("j", VInterval{}).show(a), both.bind("j", VInterval{}).show(b))
			}
		}
		t.Sides = append(t.Sides, s)
	}
	return t, ty
}

// respects checks the case for a path constructor. At each end of the path, it
// must give what the switch gives for the value that is there.
func (c Ctx) respects(k Case, e VElim, v VCon, in Ctx) {
	for d := range v.Dims {
		for _, one := range []bool{false, true} {
			at := v
			at.Dims = append([]Value(nil), v.Dims...)
			at.Dims[d] = VEnd{one}
			got := elim(e, at) // without construct, so this uses the case itself
			want := elim(e, construct(at))
			if !equal(in.level(), got, want) {
				end := "0"
				if one {
					end = "1"
				}
				fail(k.Con.At, "this function doesn't respect %s: at %s = %s, this case and the value there disagree\n    this case  %s\n    the value  %s",
					k.Con.Name, k.Dims[d].Name, end, in.show(got), in.show(want))
			}
		}
	}
}

// ---- Arithmetic

// arith checks ByArithmetic(a, b), a path between two ints that are equal because of
// how + and - work. Lean's ring is the same idea.
func (c Ctx) arith(e *Call) (Term, Value) {
	if len(e.Args) != 2 {
		fail(e.Pos(), "ByArithmetic needs two ints")
	}
	a, b := c.check(e.Args[0], vInt), c.check(e.Args[1], vInt)
	av, bv := eval(c.Env, a), eval(c.Env, b)
	sum := &linear{level: c.level()}
	sum.add(av, 1)
	sum.add(bv, -1)
	for _, k := range append(sum.times, sum.constant) {
		if k != 0 {
			fail(e.Pos(), "these aren't equal by arithmetic\n    left   %s\n    right  %s", c.show(av), c.show(bv))
		}
	}
	return TPrim{Op: "arith", Args: []Term{a, b}}, VPath{vInt, av, bv}
}

// logic checks ByLogic(goal, h1, h2, ...), a path from the bool goal to true. Each h is a path from
// a bool to true or false, and the goal has to follow from those and from what is known here. This is
// where the prover for contracts meets the paths. Lean's grind [h1, h2] is the same idea.
//
// It's fine to say nothing of h1 and h2 in the result, because any two proofs of this are equal: true
// and false are separate islands.
func (c Ctx) logic(e *Call) (Term, Value) {
	if len(e.Args) == 0 {
		fail(e.Pos(), "ByLogic needs what to prove, and then what it follows from")
	}
	goal := c.check(e.Args[0], vBool)
	known := c
	for _, h := range e.Args[1:] {
		_, ty := c.infer(h)
		p, ok := ty.(VPath)
		if ok {
			ok = equal(c.level(), p.Type, vBool)
		}
		if !ok {
			fail(h.Pos(), "ByLogic needs a proof that something is true, such as (x < y) == true, but this has type %s", c.show(ty))
		}
		is, lit := p.R.(VLit)
		if !lit {
			fail(h.Pos(), "this is about %s, and it has to end with == true or == false", c.show(ty))
		}
		known = known.assume(c.refine(p.L, c.Refined...), is.V == true)
	}
	v := eval(c.Env, goal)
	known.mustProve(e.Pos(), "this by logic", v)
	return TPrim{Op: "logic", Args: []Term{goal}}, VPath{vBool, v, VLit{true}}
}

// sameByLogic checks SameByLogic(x, y), a path between two values that the prover can show to be equal.
//
// ByLogic gives a path in bool, from x == y to true. This is a path in the type of x. It's only right
// for types where == in a contract is the same as Path, and each value is an island of its own.
// See sameParts.
func (c Ctx) sameByLogic(e *Call) (Term, Value) {
	if len(e.Args) != 2 {
		fail(e.Pos(), "SameByLogic needs two values")
	}
	x, ty := c.infer(e.Args[0])
	y := c.check(e.Args[1], ty)
	xv, yv := eval(c.Env, x), eval(c.Env, y)
	goal := c.sameParts(e.Pos(), ty, xv, yv)
	for _, f := range onlyKeys(c.level(), goal, nil) {
		c = c.assume(f, true)
	}
	c.mustProve(e.Pos(), "that these are the same", goal)
	return TPrim{Op: "arith", Args: []Term{x, y}}, VPath{ty, xv, yv}
}

// sameParts says that x and y are equal. What is the same by computing needs no prover.
func (c Ctx) sameParts(at token.Pos, ty, x, y Value) Value {
	if equal(c.level(), x, y) {
		return VLit{true}
	}
	// What the prover can't compare is looked at in both cases of a condition. Often it's the same in
	// each.
	if !decidable(ty) {
		if v, ok := x.(VIf); ok {
			return choose(v.Cond, func() Value { return c.sameParts(at, ty, v.Then, y) }, func() Value { return c.sameParts(at, ty, v.Else, y) })
		}
		if v, ok := y.(VIf); ok {
			return choose(v.Cond, func() Value { return c.sameParts(at, ty, x, v.Then) }, func() Value { return c.sameParts(at, ty, x, v.Else) })
		}
	}
	if d, ok := ty.(VData); ok && d.D.Struct && !d.D.Partial && d.D.Mutex == "" && len(d.D.Guards) == 0 {
		var all []Value
		for i, f := range d.D.Cons[0].Fields {
			all = append(all, c.sameParts(at, eval(d.Args, f), structField(d.D, d.Args, i, x), structField(d.D, d.Args, i, y)))
		}
		return both(all...)
	}
	if d, ok := ty.(VData); ok && d.D.Partial {
		fail(at, "the prover can't compare these, because %s", d.D.others())
	}
	if !decidable(ty) {
		fail(at, "these aren't the same by computing, and the prover can't compare values of type %s\n    left   %s\n    right  %s", c.show(ty), c.show(x), c.show(y))
	}
	return eval(c.Env, c.fieldwise(ty, c.quote(x), c.quote(y)))
}

// decidable reports whether == in a contract is Path for this type, which the prover knows how to use.
func decidable(ty Value) bool {
	t, ok := ty.(VPrim)
	return ok && (isNum(t) || t.Op == "bool" || t.Op == "string" || t.Op == "map" && decidable(t.Args[1]))
}

// onlyKeys adds, for each map m and key k that v looks up in it: if m has k and only one key, then
// each key of m is k. The prover doesn't count keys itself.
func onlyKeys(level int, v Value, known []Value) []Value {
	switch v := v.(type) {
	case VIf:
		for _, x := range []Value{v.Cond, v.Then, v.Else} {
			known = onlyKeys(level, x, known)
		}
	case VPrim:
		for _, a := range v.Args {
			known = onlyKeys(level, a, known)
		}
		if v.Op != "has" {
			break
		}
		m, k, ty := v.Args[0], v.Args[1], v.Args[2]
		is := func(j Value) Value { return VLam{"_", func(Value) Value { return sameKey(ty, j, k) }} }
		all := prim("every", m, VLam{"j", is}, ty, VLit{true})
		f := implies(both(v, prim("==", prim("len", m), VLit{int64(1)})), all)
		for _, x := range known {
			if equal(level, x, f) {
				return known
			}
		}
		known = append(known, f)
	}
	return known
}

// linear is a sum of unknown ints, each some number of times. Overflow is fine:
// if a sum is zero modulo 2^64, it is modulo 2^32 too.
type linear struct {
	level    int
	unknowns []Value
	times    []int64
	constant int64
}

func (s *linear) add(v Value, times int64) {
	switch v := v.(type) {
	case VLit:
		s.constant += times * v.V.(int64)
		return
	case VPrim:
		switch v.Op {
		case "+":
			s.add(v.Args[0], times)
			s.add(v.Args[1], times)
			return
		case "-":
			s.add(v.Args[0], times)
			s.add(v.Args[1], -times)
			return
		case "*":
			for i := range 2 {
				if l, ok := v.Args[i].(VLit); ok {
					s.add(v.Args[1-i], times*l.V.(int64))
					return
				}
			}
		}
	}
	for i, u := range s.unknowns {
		if equal(s.level, u, v) {
			s.times[i] += times
			return
		}
	}
	s.unknowns, s.times = append(s.unknowns, v), append(s.times, times)
}
