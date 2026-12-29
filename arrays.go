package main

// arrays.go: arrays, literals without their types, and structs without a name.
//
// An array is a value, as an int is. Assigning one copies it, so nobody can see it change.
// In the theory it's the same as a slice, but its length is always known, from its type.

import (
	"go/constant"
	"go/token"
)

type (
	ArrayType struct { // [Len]Elem
		At   token.Pos
		Len  Expr // nil for [...]
		Elem Expr
	}
	Elided struct { // {1, 2} inside another literal, which says what type it has
		At   token.Pos
		Keys []Expr // nil if there are none
		Vals []Expr
		End  token.Pos
	}
)

func (e *ArrayType) Pos() token.Pos { return e.At }
func (e *Elided) Pos() token.Pos    { return e.At }

func isArray(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && p.Op == "array"
}

// isList reports whether xs[i] works, and xs isn't a string or a map.
func isList(ty Value) bool { return isSlice(ty) || isArray(ty) }

func arrayLen(ty Value) int64 { return ty.(VPrim).Args[1].(VLit).V.(int64) }

func (c Ctx) arrayType(e *ArrayType) (Term, Value) {
	if e.Len == nil {
		fail(e.At, "[...] only works at the start of a literal, as in [...]int{1, 2}")
	}
	t, l := c.typ(e.Elem)
	k, ok := c.constant(e.Len)
	if !ok {
		fail(e.Len.Pos(), "the length of an array has to be a constant")
	}
	n := c.converted(e.Len, k, vInt).term().(TLit).V.(int64)
	if n < 0 {
		fail(e.Len.Pos(), "the length of an array can't be negative")
	}
	return TPrim{Op: "array", Args: []Term{t, TLit{n}}}, VUniv{Level: l}
}

// wholeArray writes an array in a way that shows its length.
func wholeArray(v, ty Value) Value {
	if p, ok := v.(VPrim); ok && p.Op == "build" {
		if _, ok := p.Args[0].(VLit); ok {
			return v
		}
	}
	return VPrim{Op: "build", Args: []Value{VLit{arrayLen(ty)}, VLam{"i", func(i Value) Value { return prim("at", v, i) }}}}
}

// ---- Literals

// elements parses {x, y} or {k: x, l: y}, after the {.
func (p *parser) elements(at token.Pos) *Elided {
	defer p.inside(false)()
	e := &Elided{At: at}
	one := func() Expr {
		if t := p.peek(); t.kind == token.LBRACE {
			p.next()
			return p.elements(t.pos)
		}
		return p.expr()
	}
	keys := false
	for p.peek().kind != token.RBRACE {
		x := one()
		var k Expr
		if p.got(token.COLON) {
			k, x, keys = x, one(), true
		}
		e.Keys, e.Vals = append(e.Keys, k), append(e.Vals, x)
		if !p.got(token.COMMA) {
			break
		}
	}
	e.End = p.want(token.RBRACE).pos
	if !keys {
		e.Keys = nil
	}
	return e
}

// fill gives the literals inside e the types that were left out.
func (c Ctx) fill(e Expr) Expr {
	switch e := e.(type) {
	case *SliceLit:
		if !anyElided(e.Vals) {
			return e
		}
		out := *e
		if out.Ty == nil {
			out.Ty = c.litType(e)
		}
		out.Vals = c.fillAll(e.Vals, out.Ty.(VPrim).Args[0])
		return &out
	case *MapLit:
		if !anyElided(e.Vals) && !anyElided(e.Keys) {
			return e
		}
		ty := e.Ty
		if ty == nil {
			t, _ := c.mapType(e.Type)
			ty = eval(c.Env, t)
		}
		args := ty.(VPrim).Args
		return &MapLit{Type: e.Type, Ty: ty, Keys: c.fillAll(e.Keys, args[0]), Vals: c.fillAll(e.Vals, args[1])}
	case *StructLit: // it may be a slice or a map with a type of its own
		t, _ := c.infer(e.Type)
		ty := eval(c.Env, t)
		if isList(ty) || isMap(ty) {
			x := &Elided{At: e.Pos(), Keys: e.Keys, Vals: e.Values, End: e.End}
			for _, id := range e.Names {
				x.Keys = append(x.Keys, id)
			}
			return c.full(x, ty)
		}
		if e.Keys != nil {
			fail(e.Pos(), "%s isn't a map or a slice, so write names of fields before the colons", c.show(ty))
		}
		for _, v := range e.Values {
			if x, ok := v.(*Elided); ok {
				fail(x.At, "Go needs the type of this literal here")
			}
		}
	}
	return e
}

func anyElided(es []Expr) bool {
	for _, e := range es {
		if _, ok := e.(*Elided); ok {
			return true
		}
	}
	return false
}

func (c Ctx) fillAll(es []Expr, ty Value) []Expr {
	out := make([]Expr, len(es))
	for i, e := range es {
		out[i] = e
		if x, ok := e.(*Elided); ok {
			out[i] = c.full(x, ty)
		}
	}
	return out
}

// full is x as a literal of type ty.
func (c Ctx) full(x *Elided, ty Value) Expr {
	switch {
	case isPointer(ty):
		return &AddressOf{x.At, c.full(x, ty.(VPrim).Args[0])}
	case isList(ty):
		return c.fill(&SliceLit{Type: &Slice{At: x.At}, Ty: ty, Keys: x.Keys, Vals: x.Vals})
	case isMap(ty):
		if x.Keys == nil && len(x.Vals) > 0 {
			fail(x.At, "a map needs a key before each value")
		}
		return c.fill(&MapLit{Type: &MapType{At: x.At}, Ty: ty, Keys: x.Keys, Vals: x.Vals})
	}
	s := &StructLit{Type: &Known{x.At, ty, VUniv{Level: 0}}, Values: x.Vals, End: x.End}
	for _, k := range x.Keys {
		id, ok := k.(*Ident)
		if !ok {
			fail(x.At, "name all of the fields here, or none")
		}
		s.Names = append(s.Names, id)
	}
	return s
}

// litType is the type of a slice or an array literal.
func (c Ctx) litType(e *SliceLit) Value {
	switch {
	case e.Ty != nil:
		return e.Ty
	case e.Array != nil && e.Array.Len == nil:
		t, _ := c.typ(e.Array.Elem)
		_, n := c.places(e)
		return prim("array", eval(c.Env, t), VLit{n})
	case e.Array != nil:
		t, _ := c.typ(e.Array)
		return eval(c.Env, t)
	}
	t, _ := c.typ(e.Type)
	return eval(c.Env, t)
}

// places says where each value of a literal goes, as in {5: x, y}, and how many there are.
func (c Ctx) places(e *SliceLit) (at []int64, n int64) {
	next := int64(0)
	seen := map[int64]bool{}
	for i := range e.Vals {
		if e.Keys != nil && e.Keys[i] != nil {
			k, ok := c.constant(e.Keys[i])
			if !ok {
				fail(e.Keys[i].Pos(), "the index before a value has to be a constant")
			}
			next, _ = constant.Int64Val(constant.ToInt(c.converted(e.Keys[i], k, vInt).val))
		}
		if seen[next] || next < 0 {
			fail(e.Vals[i].Pos(), "the index %d can't be used here, or not twice", next)
		}
		seen[next] = true
		at = append(at, next)
		next++
		n = max(n, next)
	}
	return at, n
}

func (c Ctx) sliceLit(e *SliceLit) (Term, Value) {
	ty := c.litType(e)
	elem := ty.(VPrim).Args[0]
	at, n := c.places(e)
	if isArray(ty) {
		if n > arrayLen(ty) {
			fail(e.Pos(), "this has more values than %s has room for", c.show(ty))
		}
		n = arrayLen(ty)
	}
	rest := c.zero(elem)
	if rest == nil {
		if int(n) != len(e.Vals) {
			fail(e.Pos(), "%s has no zero value that is allowed, so give a value for each index", c.show(elem))
		}
		rest = prim("zero", elem)
	}
	vals := map[int64]Value{}
	for i, x := range e.Vals {
		vals[at[i]] = eval(c.Env, c.check(x, elem))
	}
	return c.quote(VPrim{Op: "build", Args: []Value{VLit{n}, VLam{"i", func(i Value) Value {
		if k, ok := i.(VLit); ok {
			if v := vals[k.V.(int64)]; v != nil {
				return v
			}
			return rest
		}
		out := rest
		for k := n - 1; k >= 0; k-- {
			if v := vals[k]; v != nil {
				then, other := v, out
				out = choose(prim("==", i, VLit{k}), func() Value { return then }, func() Value { return other })
			}
		}
		return out
	}}}}), ty
}

// ---- Structs without a name

// structType parses struct{ x int }, after the word struct. It becomes a struct with a name,
// which no other can have.
func (p *parser) structType(at tok) Expr {
	d := &Decl{Kind: "bundle", At: at.pos, First: p.i, toks: p.toks}
	p.fields(d, token.SEMICOLON, func(f *Field) {
		f.From = p.i
		f.X = p.typ()
		f.To = p.i
		if t := p.peek(); t.kind == token.STRING {
			p.next()
		}
	})
	d.Last = p.i
	d.Name = "struct{"
	for i, t := range p.toks[d.First+1 : d.Last-1] {
		if t.kind == token.SEMICOLON {
			d.Name += "; "
			continue
		}
		if i > 0 && t.kind == token.IDENT && p.toks[d.First+i].kind != token.PERIOD {
			d.Name += " "
		}
		if t.lit == "" {
			d.Name += t.kind.String()
		} else {
			d.Name += t.lit
		}
	}
	d.Name += "}"
	if p.unnamed == nil {
		p.unnamed = map[string]*Decl{}
	}
	if p.unnamed[d.Name] == nil {
		p.unnamed[d.Name] = d
	}
	return &Ident{At: at.pos, Name: d.Name}
}

// ---- Comparing

// goEqual is Go's l == r for structs and arrays, or nil if Go can't compare them.
func (c Ctx) goEqual(ty Value, l, r Term) Term {
	if p, ok := ty.(VPrim); ok {
		switch {
		case isFloat(p):
			return TPrim{Op: "f==", Args: []Term{l, r}}
		case isComplex(p):
			return TPrim{Op: "c==", Args: []Term{l, r}}
		case isArray(p):
			if n := arrayLen(ty); n <= 64 {
				var all Term = TLit{true}
				for i := n - 1; i >= 0; i-- {
					at := func(t Term) Term { return TPrim{Op: "at", Args: []Term{t, TLit{i}}} }
					one := c.goEqual(p.Args[0], at(l), at(r))
					if one == nil {
						return nil
					}
					all = TIf{one, all, TLit{false}}
				}
				return all
			}
			return nil
		case isNum(p), p.Op == "bool", p.Op == "string", p.Op == "error", isPointer(p), isChan(p):
			return c.fieldwise(ty, l, r)
		}
		return nil
	}
	d, ok := ty.(VData)
	if !ok || !d.D.Struct || d.D.Partial {
		return nil
	}
	var all Term = TLit{true}
	for i := len(d.D.Names) - 1; i >= 0; i-- {
		f := &Sel{Name: d.D.Names[i]}
		x, fty := c.structField(f, l, d)
		y, _ := c.structField(f, r, d)
		one := c.goEqual(fty, x, y)
		if one == nil {
			return nil
		}
		all = TIf{one, all, TLit{false}}
	}
	return all
}

// tooFar refuses arr[7] for a [3]int, as Go does, also if that never runs.
func tooFar(at token.Pos, i, ty Value) {
	if n, ok := i.(VLit); ok && isArray(ty) {
		if n, ok := n.V.(int64); ok && n >= arrayLen(ty) {
			fail(at, "this index is %d, and the array has a length of %d", n, arrayLen(ty))
		}
	}
}
