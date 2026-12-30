package main

// data.go: data types, switch, and recursion.
//
// A recursive call is allowed inside a switch, on a field of what the switch
// takes apart. The checker turns it into the induction hypothesis: a variable
// that stands for the result on that smaller value. So a recursive proof is a
// proof by induction, and a recursive function always ends.

import (
	"go/token"
	"slices"
)

// Self describes the function being checked.
type Self struct {
	Name     string
	Type     Value
	Arity    int
	Requires bool
	Types    int // how many of the arguments go in [ ]
	G        *Global
}

// Rec says which recursive calls are allowed: argument Arg must be one of the
// keys of Smaller (the level of a variable), and Smaller gives the index of the
// Local that holds the result. The other arguments must stay the same.
type Rec struct {
	Arg     int
	Smaller map[int]int
}

func (ck *Checker) data(d *Decl) {
	c := ck.newCtx(d)
	names := map[string]bool{d.Name: true}
	for _, con := range d.Cons {
		names[con.Name] = true
		if ck.Globals[con.Name] != nil || builtin[con.Name] {
			fail(con.At, "%s is already declared", con.Name)
		}
	}
	if d.Name == "_" || builtin[d.Name] || len(names) != len(d.Cons)+1 {
		fail(d.At, "the names in this data type clash")
	}
	if len(d.Cons) == 0 {
		fail(d.At, "a data type needs at least one constructor")
	}

	data := &Data{Name: d.Name}
	var self []Term // the data type applied to its own parameters
	for _, p := range d.TParams {
		t, k := c.typeParam(p)
		if k != kindType || boundOf(p.Type) != "" {
			fail(p.Type.Pos(), "a data type's parameters must be ordinary types for now")
		}
		c = c.bind(p.Name, eval(c.Env, t))
	}
	n := len(d.TParams)
	for i := range n {
		self = append(self, TVar{n - 1 - i})
	}
	selfVal := eval(c.Env, TData{data, self})

	// under wraps a type or a term in the parameters.
	pi := func(t Term) Value {
		for i := n - 1; i >= 0; i-- {
			t = TPi{d.TParams[i].Name, TUniv{Level: 0}, t}
		}
		return eval(nil, t)
	}
	lam := func(t Term) Value {
		for i := n - 1; i >= 0; i-- {
			t = TLam{d.TParams[i].Name, t}
		}
		return eval(nil, t)
	}

	added := map[string]*Global{
		d.Name: {Type: pi(TUniv{Level: 0}), Val: lam(TData{data, self}), Arity: n, Kinds: make([]kind, n), Data: data},
	}
	data.Open = true
	for _, con := range d.Cons {
		dc := &DataCon{D: data, Name: con.Name, Tag: con.Tag, Params: n}
		for _, f := range con.Fields {
			// The type itself isn't in scope yet, so a field can only mention
			// it by being exactly it. That rules out types such as
			// data Bad { Make(f func(Bad) bool) }, which break the logic.
			rec := isSelf(f.Type, d)
			t := Term(TData{data, self})
			if !rec {
				var l int
				if t, l = c.typ(f.Type); l > 0 {
					fail(f.Type.Pos(), "this field is too big: it holds types")
				}
			}
			dc.Fields = append(dc.Fields, t)
			dc.Rec = append(dc.Rec, rec)
		}
		data.Cons = append(data.Cons, dc)

		// As a function: the parameters, then the fields, then the value.
		in := c
		var typ, args, params, dims []Term
		for i, f := range con.Fields {
			t := eval(c.Env, dc.Fields[i])
			typ = append(typ, quote(in.level(), t))
			in = in.bind(f.Name, t)
		}
		ty := quote(in.level(), selfVal)
		if con.Path != nil {
			// The ends of a path may use the type and the constructors so far.
			for name, g := range added {
				ck.Globals[name] = g
			}
			in.Pure = false
			ty, _ = in.typ(con.Path)
			for v := eval(in.Env, ty); ; dc.Dims++ {
				p, ok := v.(VPath)
				if !ok {
					if dc.Dims == 0 || !equal(in.level(), v, selfVal) {
						fail(con.Path.Pos(), "a path constructor of %s must be a Path in %s", d.Name, d.Name)
					}
					break
				}
				v = p.Type
			}
			for name := range added {
				delete(ck.Globals, name)
			}
			dc.Path = ty
			data.Paths = true
			for i := range n {
				params = append(params, TVar{in.level() + dc.Dims - 1 - i})
			}
		}
		for i := range typ {
			args = append(args, TVar{len(typ) + dc.Dims - 1 - i})
		}
		for i := range dc.Dims {
			dims = append(dims, TVar{dc.Dims - 1 - i})
		}
		var val Term = TCon{dc, args, dims, params}
		for range dc.Dims {
			val = TLam{"i", val}
		}
		for i := len(typ) - 1; i >= 0; i-- {
			ty = TPi{con.Fields[i].Name, typ[i], ty}
			val = TLam{con.Fields[i].Name, val}
		}
		added[con.Name] = &Global{Type: pi(ty), Val: lam(val), Arity: n + len(args), Kinds: make([]kind, n), Con: dc}
	}
	data.Open = false
	for name, g := range added {
		ck.Globals[name] = g
	}
}

func isSelf(e Expr, d *Decl) bool {
	args := []Expr{}
	if call, ok := e.(*Call); ok && call.Bracket {
		e, args = call.Fn, call.Args
	}
	id, ok := e.(*Ident)
	if !ok || id.Name != d.Name || len(args) != len(d.TParams) {
		return false
	}
	for i, a := range args {
		if v, ok := a.(*Ident); !ok || v.Name != d.TParams[i].Name {
			return false
		}
	}
	return true
}

// construct handles Some(x) where an Option[int] is wanted, so that the [int]
// can be left out.
func (c Ctx) construct(e Expr, want Value) (Term, bool) {
	call, ok := e.(*Call)
	if !ok || call.Bracket {
		return nil, false
	}
	id, ok := call.Fn.(*Ident)
	if !ok || c.lookup(id.Name) >= 0 || c.Globals[id.Name] == nil || c.Globals[id.Name].Con == nil {
		return nil, false
	}
	con := c.Globals[id.Name].Con
	if p, ok := want.(VPath); ok && con.Dims > 0 {
		return c.constructPath(call, con, p)
	}
	if con.Dims > 0 {
		return nil, false
	}
	data, ok := want.(VData)
	if !ok || data.D != con.D {
		fail(e.Pos(), "%s makes a value of type %s, but %s is needed here", con.Name, con.D.Name, c.show(want))
	}
	if con.Params > 0 {
		var us unknownTypes
		for _, a := range data.Args {
			us = append(us, unknownType{answer: a})
		}
		c.writeOut(e, id, us, 0)
	}
	return TCon{C: con, Args: c.fields(call, con, data)}, true
}

func (c Ctx) fields(call *Call, con *DataCon, data VData) []Term {
	if len(call.Args) != len(con.Fields) {
		fail(call.Pos(), "%s has %d fields, not %d", con.Name, len(con.Fields), len(call.Args))
	}
	args := make([]Term, len(call.Args))
	for i, a := range call.Args {
		args[i] = c.check(a, eval(data.Args, con.Fields[i]))
	}
	return args
}

// constructPath does the same for a path constructor, where a path is wanted.
func (c Ctx) constructPath(call *Call, con *DataCon, want VPath) (Term, bool) {
	var ty Value = want
	for {
		p, ok := ty.(VPath)
		if !ok {
			break
		}
		ty = p.Type
	}
	data, ok := ty.(VData)
	if !ok || data.D != con.D {
		return nil, false
	}
	args := c.fields(call, con, data)
	got := eval(append(append(Env(nil), data.Args...), evalAll(c.Env, args)...), con.Path)
	if !equal(c.level(), got, want) {
		fail(call.Pos(), "type mismatch\n    have  %s\n    want  %s", c.show(got), c.show(want))
	}
	var val Term = TRef{c.Globals[con.Name].Val}
	for _, a := range append(quoteAll(c.level(), data.Args), args...) {
		val = TApp{val, a}
	}
	return val, true
}

func (c Ctx) dataSwitch(s *Switch, next func(Ctx) Term) Term {
	x, ty := c.infer(s.X)
	data, ok := ty.(VData)
	if !ok {
		fail(s.X.Pos(), "switch needs a data type, but this has type %s", c.show(ty))
	}
	if data.D.Struct {
		fail(s.X.Pos(), "%s is a struct, so use its fields instead of a switch", data.D.Name)
	}
	if data.D.Open {
		fail(s.At, "%s isn't complete here", data.D.Name)
	}
	if c.Owner && data.D.Paths {
		fail(s.At, "%s has paths in it, so take it apart in a pure func: that is where the checker makes sure that the paths are respected", data.D.Name)
	}
	n := c.level()
	xv := eval(c.Env, x)

	// The result's type may mention x. In the case for Some(y), it's about
	// Some(y) instead. So find that type as a function of x: the motive.
	motive := func(Value) Value { return c.Want }
	scrut := -1
	if v, ok := xv.(VVar); ok {
		scrut = v.Level
		want := quote(n, c.Want)
		motive = func(x Value) Value {
			env := append(Env(nil), c.Env...)
			env[v.Level] = x
			return eval(env, want)
		}
	}
	// Recursion makes sense only if this switch is the whole function.
	recursive := c.Self != nil && n == c.Self.Arity && c.Literal == 0 && scrut >= 0 && !c.Self.Requires

	m := quote(n+1, motive(VVar{n, "x"}))
	cases := make([]Term, len(data.D.Cons))
	sofar := VElim{D: data.D, Motive: eval(c.Env, TLam{"x", m}), Cases: make([]Value, len(cases))}
	// In the order of the declaration, because a path's ends come before it.
	list := slices.Clone(s.Cases)
	slices.SortStableFunc(list, func(a, b Case) int {
		return c.Globals[a.Con.Name].Con.Tag - c.Globals[b.Con.Name].Con.Tag
	})
	for _, k := range list {
		con := c.Globals[k.Con.Name].Con
		if con.D != data.D {
			fail(k.Con.At, "%s belongs to %s, not %s", con.Name, con.D.Name, data.D.Name)
		}
		if cases[con.Tag] != nil {
			fail(k.Con.At, "%s already has a case", con.Name)
		}
		in := c.inner()
		var fields, dims []Value
		seen := map[string]bool{}
		for i, id := range k.Names {
			if seen[id.Name] && id.Name != "_" {
				fail(id.At, "%s is used twice", id.Name)
			}
			seen[id.Name] = true
			c.noShadow(id.Name, id.At)
			in = in.bind(id.Name, eval(data.Args, con.Fields[i]))
			fields = append(fields, in.Env[in.level()-1])
		}
		if len(k.Dims) != con.Dims {
			fail(k.Con.At, "%s has %d dimensions, not %d", con.Name, con.Dims, len(k.Dims))
		}
		for _, id := range k.Dims {
			c.noShadow(id.Name, id.At)
			in = in.bind(id.Name, VInterval{})
			dims = append(dims, in.Env[in.level()-1])
		}
		if con.Dims > 0 {
			in.Pure = false // erased
		}
		value := VCon{con, fields, dims, data.Args}
		rec := &Rec{scrut, map[int]int{}}
		count := len(fields) + len(dims)
		for i, f := range fields {
			if con.Rec[i] {
				rec.Smaller[f.(VVar).Level] = in.level()
				in = in.bind("result for "+k.Names[i].Name, motive(f))
				in.Locals[in.level()-1].Hidden = true
				count++
			}
		}
		in.Rec = nil
		if recursive {
			in.Rec = rec
		}
		in.Want = motive(value)
		if scrut >= 0 {
			in = in.isNow(scrut, value)
		}
		body := in.stmts(k.Body.List, func(c2 Ctx) Term { return next(c2.leave(c)) })
		for range count {
			body = TLam{"x", body}
		}
		cases[con.Tag] = body
		sofar.Cases[con.Tag] = eval(c.Env, body)
		c.respects(k, sofar, value, in)
	}
	for i, t := range cases {
		if t == nil {
			fail(s.At, "there is no case for %s", data.D.Cons[i].Name)
		}
	}
	return TElim{D: data.D, Motive: TLam{"x", m}, Cases: cases, X: x}
}

// isNow is for a case of a switch on a variable. In there, what is known about the variable is known
// about this value too, because no other value gets here.
func (c Ctx) isNow(level int, v Value) Ctx {
	r := refined{level, v}
	c.Refined = append(c.Refined[:len(c.Refined):len(c.Refined)], r)
	for _, f := range c.Facts {
		if now := c.refine(f.V, r); !equal(c.level(), now, f.V) {
			c = c.assume(now, f.Is)
		}
	}
	return c
}

type refined struct {
	level int
	val   Value
}

func (c Ctx) refine(v Value, rs ...refined) Value {
	for _, r := range rs {
		env := slices.Clone(c.Env)
		env[r.level] = r.val
		v = eval(env, quote(c.level(), v))
	}
	return v
}

// recurse checks a call of the function that is being defined.
func (c Ctx) recurse(e Expr, args []Expr) (Term, Value) {
	if c.Self.Requires {
		fail(e.Pos(), "a func with a requires can't call itself yet")
	}
	if c.Rec == nil {
		fail(e.Pos(), "%s can call itself only inside a switch on one of its parameters, and that switch must come first", c.Self.Name)
	}
	if len(args) != c.Self.Arity {
		fail(e.Pos(), "a recursive call needs all %d arguments, counting the types", c.Self.Arity)
	}
	ty := c.Self.Type
	found := -1
	for i, a := range args {
		pi := ty.(VPi)
		v := eval(c.Env, c.check(a, pi.Dom))
		if i == c.Rec.Arg {
			x, ok := v.(VVar)
			if ok {
				found, ok = c.Rec.Smaller[x.Level]
			}
			if !ok {
				fail(a.Pos(), "this must be a field taken out by the switch, so that the recursion ends")
			}
		} else if !equal(c.level(), v, c.Env[i]) {
			fail(a.Pos(), "a recursive call can only change the value that the switch is on, for now")
		}
		ty = pi.Cod(v)
	}
	return TVar{c.level() - 1 - found}, c.Locals[found].Type
}

func (c Ctx) noShadow(name string, at token.Pos) {
	if i := c.lookup(name); i >= 0 && c.Locals[i].Kind != kindType {
		fail(at, "%s is already a type parameter that gets specialised, so pick another name", name)
	}
}
