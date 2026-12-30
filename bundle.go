package main

// bundle.go: an operation together with the laws it obeys.
//
//	pure type Functor[F[_] any] struct {
//		Map         func[A, B any](f func(A) B, x F[A]) F[B]
//		MapIdentity proof[A any](x F[A]) Path(F[A], Map[A, A](Identity[A], x), x)
//	}
//	pure var ListFunctor = Functor[List]{Map: MapList, MapIdentity: MapListIdentity}
//
// Lean calls these a structure and an instance. They exist only at compile time:
// in a copy for ListFunctor, M.Map is simply MapList.
//
// A struct of plain data is something else: see struct.go.
//
// Build is here too. It is how a pure func makes a slice.

import (
	"go/token"
	"strings"
)

type Field struct {
	At       token.Pos
	Name     string
	Text     string // the Go for its type
	Embedded bool
	Proof    bool
	X        Expr // its type in a bundle, or its value in a value
	From, To int  // the tokens of X
}

// Bundle holds the type of each field. It may use the bundle's parameters and
// the fields before it. This is what lets a law talk about Map.
type Bundle struct {
	Decl  *Decl
	Types []Term
	Level int
}

func newChecker() *Checker {
	wide = false
	return &Checker{ForAll: map[string]bool{}, Vars: map[string]bool{}, Globals: map[string]*Global{"error.Error": errorMethod}, Bundles: map[string]*Bundle{}, Missing: map[token.Pos]string{}, Grows: map[string]bool{}, Viewed: map[Expr]bool{}, InBrackets: map[string]bool{}, Deep: map[string]bool{}, LooksAt: map[param]bool{}, Given: map[token.Pos]token.Pos{}, Replaced: map[string]bool{}, Answers: map[asked][]Fact{}}
}

// ---- Parsing

func (p *parser) bundle(d *Decl) token.Pos {
	d.Kind = "bundle"
	defer p.anyIsValue(true)()
	end := p.fields(d, token.SEMICOLON, func(f *Field) {
		if t := p.peek(); t.kind == token.IDENT && t.lit == "proof" {
			// proof[A any](x A) B has the type func[A any](x A) B.
			f.Proof = true
			p.toks[p.i].kind = token.FUNC
		}
		at := p.i
		f.X = p.typ()
		f.Text = p.between(at)
		p.got(token.STRING) // a tag
	})
	from := p.i
	if d.Requires = p.contract("requires")["requires"]; p.i > from {
		last := p.toks[p.i-1]
		end = last.pos
		size := len(last.lit)
		if size == 0 {
			size = len(last.kind.String())
		}
		p.erase = append(p.erase, span{from: p.file.Offset(p.toks[from-1].pos) + 1, to: p.file.Offset(end) + size})
	}
	d.Last = p.i - 1
	p.endDecl()
	return end
}

func (p *parser) value(d *Decl) token.Pos {
	p.want(token.ASSIGN)
	if len(d.TParams) == 0 { // it could be a struct, see variable
		at, erased := p.i, len(p.erase)
		d.X = p.expr()
		p.i, p.erase = at, p.erase[:erased]
	}
	d.Result = p.typ()
	end := p.fields(d, token.COMMA, func(f *Field) {
		p.want(token.COLON)
		f.From = p.i
		f.X = p.expr()
		f.To = p.i
	})
	p.endDecl()
	return end
}

func (p *parser) fields(d *Decl, sep token.Token, rest func(*Field)) token.Pos {
	p.want(token.LBRACE)
	seen := map[string]bool{}
	for p.peek().kind != token.RBRACE {
		var group []Field // X, Y int
		embedded := ""
		if sep == token.SEMICOLON {
			embedded = p.embeds()
		}
		if embedded != "" {
			group = append(group, Field{At: p.peek().pos, Name: embedded, Embedded: true})
		}
		for embedded == "" {
			id := p.want(token.IDENT)
			if seen[id.lit] {
				fail(id.pos, "%s is there twice", id.lit)
			}
			seen[id.lit] = true
			group = append(group, Field{At: id.pos, Name: id.lit})
			if sep == token.COMMA || !p.got(token.COMMA) {
				break
			}
		}
		f := group[len(group)-1]
		rest(&f)
		for _, g := range group {
			g.Proof, g.X, g.From, g.To, g.Text = f.Proof, f.X, f.From, f.To, f.Text
			d.Fields = append(d.Fields, g)
		}
		if !p.got(sep) {
			break
		}
	}
	return p.want(token.RBRACE).pos
}

// ---- Checking

func (ck *Checker) bundle(d *Decl) {
	if d.Name == "_" || builtin[d.Name] {
		fail(d.At, "%s can't be used as a declaration's name", d.Name)
	}
	c := ck.newCtx(d)
	g := &Global{Arity: len(d.TParams), Decl: d}
	var doms, vars []Term
	for i, p := range d.TParams {
		t, k := c.typeParam(p)
		if k == kindLaw {
			fail(p.Type.Pos(), "put this proof in a bundle, and take that as the parameter")
		}
		doms, g.Kinds = append(doms, t), append(g.Kinds, k)
		vars = append(vars, TVar{len(d.TParams) - 1 - i})
		c = c.bind(p.Name, eval(c.Env, t))
		c.Locals[i].Kind = k
	}
	var typ, val Term
	if d.Kind == "bundle" {
		b := &Bundle{Decl: d}
		c := c
		c.Pure = false
		level := 1 // at least, so that it can't pass for an ordinary type
		for i, f := range d.Fields {
			t, l := c.typ(f.X)
			level = max(level, l)
			b.Types = append(b.Types, t)
			v := eval(c.Env, t)
			if _, ok := v.(VPath); ok {
				d.Fields[i].Proof = true
			}
			c = c.bind(f.Name, v)
		}
		b.Level = level
		ck.Bundles[d.Name] = b
		typ, val = TUniv{Level: level}, TPrim{Op: "type " + d.Name, Args: vars}
	} else {
		typ, val = c.value(d)
	}
	for i := len(doms) - 1; i >= 0; i-- {
		typ = TPi{d.TParams[i].Name, doms[i], typ}
		val = TLam{d.TParams[i].Name, val}
	}
	g.Type, g.Val = eval(nil, typ), eval(nil, val)
	ck.Globals[d.Name] = g
}

// value checks Functor[List]{Map: MapList, ...}.
func (c Ctx) value(d *Decl) (typ, val Term) {
	free := c
	free.Pure = false
	typ, _ = free.typ(d.Result)
	want := eval(c.Env, typ)
	if data, ok := want.(VData); ok && data.D.Struct {
		fail(d.At, "%s is an ordinary struct, so make its values inside a pure func: %s{...}", data.D.Name, data.D.Name)
	}
	if !c.isBundle(want) {
		fail(d.Result.Pos(), "this must be a pure struct type, such as Functor[List]")
	}
	return typ, c.record(d.At, want, d.Fields)
}

// bundleLit checks Settled[Ok]{From: t, After: ...} inside of a proof. In Lean that's ⟨t, ...⟩, a
// proof of ∃ t, ... . It holds types or proofs, so it can't be there when the program runs.
func (c Ctx) bundleLit(e *StructLit, want Value) Term {
	name := want.(VPrim).Op[len("type "):]
	if c.Pure {
		fail(e.Pos(), "%s exists only at compile time, so only a proof can make one here. Outside of a func, pure var works too", name)
	}
	if len(e.Names) != len(e.Values) {
		fail(e.Pos(), "give the names of the fields, as in %s{%s: ...}", name, c.Bundles[name].Decl.Fields[0].Name)
	}
	var fields []Field
	for i, id := range e.Names {
		for _, f := range fields {
			if f.Name == id.Name {
				fail(id.At, "%s is there twice", id.Name)
			}
		}
		fields = append(fields, Field{At: id.At, Name: id.Name, X: e.Values[i]})
	}
	return c.record(e.Pos(), want, fields)
}

// record checks each field against its type, which may mention the fields before it.
func (c Ctx) record(at token.Pos, want Value, fields []Field) Term {
	b := c.Bundles[want.(VPrim).Op[len("type "):]]
	env := append(Env(nil), want.(VPrim).Args...)
	rec := TRecord{}
	for i, w := range b.Decl.Fields {
		ty := eval(env, b.Types[i])
		var f *Field
		for j := range fields {
			if fields[j].Name == w.Name {
				f = &fields[j]
			}
		}
		if f == nil {
			what := "field"
			if w.Proof {
				what = "proof"
			}
			fail(at, "%s has no %s %s\n    want  %s", b.Decl.Name, what, w.Name, c.show(ty))
		}
		f.Proof = w.Proof
		in := c
		in.Pure = c.Pure && !w.Proof
		t := in.check(f.X, ty)
		rec.Names, rec.Vals = append(rec.Names, w.Name), append(rec.Vals, t)
		env = append(env, eval(c.Env, t))
	}
	for _, f := range fields {
		known := false
		for _, w := range b.Decl.Fields {
			known = known || w.Name == f.Name
		}
		if !known {
			fail(f.At, "%s has no field %s", b.Decl.Name, f.Name)
		}
	}
	return rec
}

func (c Ctx) isBundle(v Value) bool {
	p, ok := v.(VPrim)
	return ok && strings.HasPrefix(p.Op, "type ")
}

func (c Ctx) field(e *Sel) (Term, Value) {
	if q := c.qualified(e); q != nil {
		return c.infer(q)
	}
	c.promote(e)
	if id, ok := e.X.(*Ident); ok && id.Name == "sync" && c.lookup("sync") < 0 {
		if e.Name != "Mutex" && e.Name != "RWMutex" {
			fail(e.At, "sync.%s isn't supported here", e.Name)
		}
		c.Sync = true
		return TPrim{Op: "sync." + e.Name}, VUniv{Level: 0}
	}
	if id, ok := e.X.(*Ident); ok && c.lookup(id.Name) < 0 && c.Globals[id.Name] == nil && !c.Vars[id.Name] {
		full := id.Name + "." + e.Name
		if h := c.hint(id.Name, e.Name); h != "" {
			fail(e.At, "undefined: %s\n    say what you believe about it first. Go knows this much:  %s", full, h)
		}
		fail(e.At, "undefined: %s\n    if %s is a Go package, say what you believe about it first, as in  trusted func %s(n int) error  or  trusted type %s", full, id.Name, full, full)
	}
	x, ty := c.peek(e.X)
	if data, ok := ty.(VData); ok && data.D.Struct {
		return c.plainField(e, x, data)
	}
	if isPointer(ty) { // p.X means (*p).X
		if t, ty := c.steadyField(e, eval(c.Env, x), ty.(VPrim).Args[0]); t != nil {
			return t, ty
		}
		x, ty = c.load(e.X, eval(c.Env, x), ty)
		if data, ok := ty.(VData); ok && data.D.Struct {
			return c.plainField(e, x, data)
		}
	}
	if !c.isBundle(ty) {
		fail(e.At, "only a pure struct has fields here, but this has type %s", c.show(ty))
	}
	self := eval(c.Env, x)
	b := c.Bundles[ty.(VPrim).Op[len("type "):]]
	env := append(Env(nil), ty.(VPrim).Args...)
	for i, f := range b.Decl.Fields {
		if f.Name == e.Name {
			if f.Proof && c.Pure {
				fail(e.At, "%s is a proof, and proofs are erased, so a pure func can't use it", e.Name)
			}
			return TProj{x, e.Name}, eval(env, b.Types[i])
		}
		env = append(env, proj(self, f.Name))
	}
	fail(e.At, "%s has no field %s", b.Decl.Name, e.Name)
	return nil, nil
}

func proj(x Value, name string) Value {
	if r, ok := x.(VRecord); ok {
		for i, n := range r.Names {
			if n == name {
				return r.Vals[i]
			}
		}
	}
	return VProj{x, name}
}

// ---- Build

const buildFunc = `
// Build makes the slice of f(0) up to f(n-1).
func Build[A any](n int, f func(int) A) []A {
	xs := make([]A, n)
	for i := range xs {
		xs[i] = f(i)
	}
	return xs
}
`

// build checks Build[A](n, func(i int) A { ... }). The function may assume that
// i is in range, so it can index another slice of the same length.
func (c Ctx) build(e *Call) (Term, Value) {
	b, ok := e.Fn.(*Call)
	if !ok {
		return nil, nil
	}
	if id, ok := b.Fn.(*Ident); !ok || id.Name != "Build" || c.lookup("Build") >= 0 {
		return nil, nil
	}
	if len(b.Args) != 1 || len(e.Args) != 2 {
		c.infer(b.Fn) // reports how to write it
	}
	f, ok := e.Args[1].(*FuncLit)
	if !ok {
		c.infer(b.Fn)
	}
	c.Checker.Build = c.Checker.Build || c.Pure
	t, _ := c.typ(b.Args[0])
	elem := eval(c.Env, t)
	n := c.check(e.Args[0], vInt)
	nv, zero := eval(c.Env, n), VLit{int64(0)}
	c.mustProve(e.Args[0].Pos(), "that this length isn't negative", prim("<=", zero, nv))
	i := c.fresh("i") // f's parameter, once it's bound
	in := c.assume(prim("<=", zero, i), true).assume(prim("<", i, nv), true)
	fn := in.check(f, VPi{"i", vInt, func(Value) Value { return elem }})
	return TPrim{Op: "build", Args: []Term{n, fn}}, prim("[]", elem)
}
