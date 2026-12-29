package main

// struct.go: structs that are there when the program runs.
//
//	pure type Slot struct {
//		Length int
//		Index  int
//	} requires 0 <= Index && Index < Length
//
// This is a record with a hidden last field: a proof of what it requires. Its
// type depends on the fields above it. Whoever writes Slot{...} must be able to
// prove it, and whoever has a Slot may rely on it. Go gets a plain struct.
//
// Inside, it's a data type with one constructor. A field is a switch on that,
// and two structs are equal if their fields are. The hidden proof needs no
// comparing, because two proofs that a bool is true are always equal.

import (
	"go/token"
	"slices"
	"strings"
)

// plain reports whether a struct is ordinary data. Without a requires, one that
// holds proofs or functions is a bundle, which exists only at compile time.
func (ck *Checker) plain(d *Decl) bool {
	if len(d.Requires) > 0 {
		return true
	}
	for _, p := range d.TParams {
		if id, ok := p.Type.(*Ident); boundOf(p.Type) == "" && (!ok || id.Name != "any") {
			return false
		}
	}
	for _, f := range d.Fields {
		x := f.X
		if c, ok := x.(*Call); ok {
			x = c.Fn
		}
		switch x := x.(type) {
		case *FuncType:
			if _, says := x.Result.(*Binary); says || f.Proof || len(d.TParams) > 0 || ck.InBrackets[d.Name] {
				return false
			}
		case *Binary:
			return false
		case *Ident:
			if x.Name == "Path" || ck.Bundles[x.Name] != nil {
				return false
			}
		}
	}
	return len(d.Fields) > 0 || len(d.TParams) == 0
}

func (ck *Checker) structure(d *Decl) {
	if d.Name == "_" || builtin[d.Name] {
		fail(d.At, "%s can't be used as a declaration's name", d.Name)
	}
	c := ck.newCtx(d)
	var self []Term
	n := len(d.TParams)
	for i, p := range d.TParams {
		t, k := c.typeParam(p)
		if k != kindType {
			fail(p.Type.Pos(), "a struct with a requires can only have ordinary types as parameters for now")
		}
		c.noShadow(p.Name, p.Type.Pos())
		c = c.bind(p.Name, eval(c.Env, t))
		self = append(self, TVar{n - 1 - i})
	}
	data := &Data{Name: d.Name, Struct: true}
	con := &DataCon{D: data, Name: d.Name, Params: n, Rec: make([]bool, len(d.Fields))}
	var typ, val Term = TUniv{Level: 0}, TData{data, self}
	for i := n - 1; i >= 0; i-- {
		typ = TPi{d.TParams[i].Name, TUniv{Bound: boundOf(d.TParams[i].Type)}, typ}
		val = TLam{d.TParams[i].Name, val}
	}
	g := &Global{Type: eval(nil, typ), Val: eval(nil, val), Arity: n, Kinds: make([]kind, n), Data: data, Decl: d}
	for _, f := range d.Fields { // a pointer to itself is fine, as in Next *Node
		if at := holdsItself(f.X, d.Name); at.IsValid() {
			fail(at, "a %s can't be part of another one here, but a pointer to one can", d.Name)
		}
	}
	ck.Globals[d.Name] = g
	done := false
	defer func() {
		if !done {
			delete(ck.Globals, d.Name)
		}
	}()
	in := c
	for _, f := range d.Fields {
		if f.Name == "_" {
			fail(f.At, "a field needs a name here")
		}
		if f.Proof {
			fail(f.At, "a struct with a requires can't have proof fields too: put the condition in the requires")
		}
		t, l := c.typ(f.X)
		if l > 0 {
			fail(f.X.Pos(), "this field is too big: it holds types")
		}
		con.Fields = append(con.Fields, t)
		data.Names = append(data.Names, f.Name)
		if f.Embedded {
			data.Embedded, ck.Embeds = append(data.Embedded, f.Name), true
		}
		if isMutex(eval(c.Env, t)) {
			if data.Mutex != "" {
				fail(f.At, "a struct can only have one mutex for now, because it guards all the other fields")
			}
			data.Mutex = f.Name
			data.RW = eval(c.Env, t).(VPrim).Op == "sync.RWMutex"
		}
		in = in.bind(f.Name, eval(c.Env, t))
	}
	data.Cons = []*DataCon{con}
	in.steadyFields(data, len(d.TParams))
	in.Spec = true
	needs := conjuncts(d.Requires)
	for i, r := range needs {
		name, nilToo := fixes(r)
		k := slices.Index(data.Names, name)
		if k < 0 || !in.canFix(in.Locals[len(d.TParams)+k].Type) {
			continue
		}
		if _, ok := con.Fields[k].(TPrim); !ok { // another name for it
			con.Fields[k] = in.quote(in.Locals[len(d.TParams)+k].Type)
		}
		con.Fields[k] = fix(con.Fields[k])
		in.Locals = slices.Clone(in.Locals)
		in.Locals[len(d.TParams)+k].Type = eval(in.Env[:len(d.TParams)+k], con.Fields[k])
		needs[i] = &Known{r.Pos(), VLit{true}, vBool}
		if !nilToo {
			x := r.(*Call).Args[0]
			needs[i] = &Binary{r.Pos(), token.NEQ, x, &Ident{At: r.Pos(), Name: "nil"}}
		}
	}
	d.Requires = needs
	facts := d.Requires
	if owning(facts) || data.Mutex != "" {
		for _, p := range d.TParams {
			for _, r := range d.Requires {
				if mentionsIdent(r, p.Name) {
					fail(r.Pos(), "a requires about memory can't mention %s yet", p.Name)
				}
			}
		}
		facts = nil
		for _, r := range conjuncts(d.Requires) {
			// What is only about the fields themselves always holds. The rest is
			// about memory, and holds whenever somebody else gets the struct. So does
			// everything in a struct with a mutex: nobody else can look before Unlock.
			if owning([]Expr{r}) || data.Mutex != "" && !data.steadyOnly(r) || try(func() { in.check(r, vBool) }) != nil {
				data.Guards = append(data.Guards, r)
			} else {
				facts = append(facts, r)
			}
		}
	}
	for _, r := range facts {
		t := in.check(r, vBool)
		data.Requires = append(data.Requires, t)
		in = in.assume(eval(in.Env, t), true)
	}
	if len(data.Guards) > 0 {
		in.Owner, in.Spec = true, true
		for _, r := range conjuncts(data.Guards) {
			if k := in.claim(r); k.elem != nil && k.kind != "frozen" && k.kind != "shared" && equal(in.level(), k.elem, eval(in.Env[:n], TData{data, self})) {
				fail(r.Pos(), "a %s that owns another one, which owns another one, isn't supported yet. If nobody changes them after they're made, say frozen(...) instead", d.Name)
			}
		}
		in.give(data.Guards, "") // does it make sense?
	}
	done = true
}

// holdsItself finds the name of a type in one of its own fields, where that isn't behind a
// pointer or in a slice.
func holdsItself(e Expr, name string) (at token.Pos) {
	switch e := e.(type) {
	case nil, *Deref, *ChanType, *Slice:
		return token.NoPos
	case *Ident:
		if e.Name == name {
			return e.At
		}
	}
	children(e, func(n any) {
		if x, ok := n.(Expr); ok && !at.IsValid() {
			at = holdsItself(x, name)
		}
	})
	return at
}

// structLit checks Slot{Length: 3, Index: 1}.
func (c Ctx) structLit(e *StructLit) (Term, Value) {
	t, _ := c.infer(e.Type)
	if p, ok := eval(c.Env, t).(VPrim); ok && strings.HasPrefix(p.Op, opaque) {
		if len(e.Values) > 0 {
			fail(e.Pos(), "%s is trusted, so its fields aren't known here. Only %s{} works", c.show(p), c.show(p))
		}
		return c.quote(c.zero(p)), p
	}
	if want := eval(c.Env, t); c.isBundle(want) {
		return c.bundleLit(e, want), want
	}
	data, ok := eval(c.Env, t).(VData)
	if !ok || !data.D.Struct {
		fail(e.Pos(), "this isn't a struct declared above with pure type")
	}
	d := data.D
	values := make([]Expr, len(d.Names))
	if len(e.Names) == 0 {
		if len(e.Values) != len(d.Names) && len(e.Values) > 0 {
			fail(e.Pos(), "%s has %s, not %d. In checked code, give all of them", d.Name, plural(len(d.Names), "field"), len(e.Values))
		}
		copy(values, e.Values)
	}
	for i, id := range e.Names {
		k := d.field(id.Name)
		if k < 0 {
			fail(id.At, "%s has no field %s", d.Name, id.Name)
		}
		if values[k] != nil {
			fail(id.At, "%s is there twice", id.Name)
		}
		values[k] = e.Values[i]
	}
	args := make([]Term, len(values))
	for k, v := range values {
		if v == nil && d.Names[k] == d.Mutex {
			args[k] = TPrim{Op: "unlocked"} // the zero value
			continue
		}
		if v == nil {
			z := c.zero(eval(data.Args, d.Cons[0].Fields[k]))
			if z == nil {
				fail(e.End, "%s is missing, and its zero value isn't allowed or not known here", d.Names[k])
			}
			args[k] = c.quote(z)
			continue
		}
		if c.Grows[d.Names[k]] && lends(eval(data.Args, d.Cons[0].Fields[k])) && !c.Spec && !c.handedOver(v) {
			c.needsOwn(v.Pos(), d.Names[k], eval(data.Args, d.Cons[0].Fields[k]))
		}
		args[k] = c.check(v, eval(data.Args, d.Cons[0].Fields[k]))
		c.keeps(d, d.Names[k], eval(data.Args, d.Cons[0].Fields[k]), eval(c.Env, args[k]))
	}
	con := TCon{C: d.Cons[0], Args: args, Params: quoteAll(c.level(), data.Args)}
	for _, r := range d.requires(data.Args, eval(c.Env, con)) {
		c.mustProve(e.Pos(), "what "+d.Name+" requires", r)
	}
	return con, data
}

func (d *Data) field(name string) int {
	for i, n := range d.Names {
		if n == name {
			return i
		}
	}
	return -1
}

// requires gives the conditions that a struct x meets. args are its type arguments.
func (d *Data) requires(args []Value, x Value) (out []Value) {
	env := append(Env(nil), args...)
	for i := range d.Names {
		env = append(env, structField(d, args, i, x))
	}
	for _, r := range d.Requires {
		out = append(out, eval(env, r))
	}
	return out
}

// structField is field k of x.
func structField(d *Data, args []Value, k int, x Value) Value {
	return elim(VElim{
		D:      d,
		Motive: VLam{"x", func(Value) Value { return eval(args, d.Cons[0].Fields[k]) }},
		Cases:  []Value{eval(nil, pick(d, k))},
		Field:  k + 1,
		Params: args,
	}, x)
}

// pick is the case of a switch that takes out field k.
func pick(d *Data, k int) Term {
	var t Term = TVar{len(d.Names) - 1 - k}
	for i := len(d.Names) - 1; i >= 0; i-- {
		t = TLam{d.Names[i], t}
	}
	return t
}

// whichField undoes pick.
func (v VElim) whichField() int {
	f := v.Cases[0]
	for i := range v.D.Names {
		f = apply(f, VLit{i})
	}
	return f.(VLit).V.(int)
}

func (c Ctx) structField(e *Sel, x Term, data VData) (Term, Value) {
	k := data.D.field(e.Name)
	if k < 0 {
		fail(e.At, "%s has no field %s", data.D.Name, e.Name)
	}
	ty := eval(data.Args, data.D.Cons[0].Fields[k])
	return TElim{
		D:      data.D,
		Motive: TLam{"x", quote(c.level()+1, ty)},
		Cases:  []Term{pick(data.D, k)},
		Field:  k + 1,
		X:      x,
		Params: quoteAll(c.level(), data.Args),
	}, ty
}

// structsIn adds the structs whose fields v uses to known. It doesn't look inside
// an unfinished if or a function, where they may depend on a condition.
func structsIn(level int, v Value, known []VElim) []VElim {
	visit := func(vs ...Value) {
		for _, v := range vs {
			known = structsIn(level, v, known)
		}
	}
	switch v := v.(type) {
	case VPrim:
		visit(v.Args...)
	case VApp:
		visit(v.Fn, v.Arg)
		if v.Ends != nil {
			visit(v.Ends[0], v.Ends[1])
		}
	case VCon:
		visit(v.Args...)
	case VElim:
		if visit(v.X); v.D.Struct {
			for _, k := range known {
				if k.D == v.D && equal(level, k.X, v.X) {
					return known
				}
			}
			known = append(known, v)
		}
	}
	return known
}

// ends gives the values at 0 and 1 of an int that is part way along a path.
func ends(v Value) (from, to Value, ok bool) {
	switch v := v.(type) {
	case VApp:
		if v.Ends != nil {
			return v.Ends[0], v.Ends[1], true
		}
	case VElim: // a field of a struct that is part way
		if v.D.Struct {
			if from, to, ok = ends(v.X); ok {
				return elim(v, from), elim(v, to), true
			}
		}
	case VPrim:
		if v.Op == "len" {
			if from, to, ok = ends(v.Args[0]); ok {
				return prim("len", from), prim("len", to), true
			}
		}
	}
	return nil, nil, false
}

// ---- Equations

// equation checks the type x == y, which is Path(T, x, y) for the type T that x
// and y have. One of them has to say what T is.
func (c Ctx) equation(at token.Pos, x, y Expr) (Term, int) {
	if c.Pure {
		fail(at, "an equation is a type only in a proof, and here code is kept")
	}
	c.Need = nil
	first, second := x, y
	if _, ok := x.(*FuncLit); ok {
		first, second = y, x // a func literal can be a path as well
	}
	var ty Value
	err := try(func() { _, ty = c.infer(first) })
	if err != nil || generic(ty) {
		var other Value
		if e := try(func() { _, other = c.infer(second) }); e == nil && (err != nil || !generic(other)) {
			ty = other
		} else if err != nil {
			panic(err)
		}
	} else if u, ok := ty.(VUniv); ok {
		_, other := c.infer(second)
		if o, ok := other.(VUniv); ok && o.Level > u.Level {
			ty = other // any == func(any) any
		}
	}
	if _, ok := ty.(VInterval); ok {
		fail(at, "two points of the interval can't be compared, except in When")
	}
	l := c.universe(c.level(), ty)
	return TPath{c.quote(ty), c.check(x, ty), c.check(y, ty)}, l
}

// universe gives the level of a type.
func (c Ctx) universe(n int, ty Value) int {
	switch v := ty.(type) {
	case VUniv:
		return v.Level + 1
	case VPi:
		return max(c.universe(n, v.Dom), c.universe(n+1, v.Cod(VVar{n, v.Name})))
	case VPath:
		return c.universe(n, v.Type)
	case VIf:
		return max(c.universe(n, v.Then), c.universe(n, v.Else))
	case VPrim:
		if v.Op == "[]" || v.Op == "array" {
			return c.universe(n, v.Args[0])
		}
		if v.Op == "map" {
			return c.universe(n, v.Args[1])
		}
		if c.isBundle(v) {
			return c.Bundles[v.Op[len("type "):]].Level
		}
	}
	return 0
}
