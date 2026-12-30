package main

// slices.go: slices that change.
//
// In the theory a slice is a value, so nobody may ever change the elements of one
// that others can see. A checked or pure func may still build a slice step by
// step, as long as nobody else has it yet:
//
//	out := make([]byte, len(data))
//	copy(out, data)
//	out[0] = 1
//	return out        from here on, it's a value
//
// A checked func can also borrow a slice from its caller:
//
//	requires reads(xs)    I only look at xs, and don't keep it. You may change it later
//	preserves owns(xs)    I may change its elements. You see that, and nobody else does
//
// append is different again. It may write to the room after the last element, which
// two slices can share. So `s.data = append(s.data, x)` makes data a field that
// grows, and nobody can take the slice in it out as a value.

import (
	"go/token"
	"reflect"
	"strings"
)

func isSlice(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && p.Op == "[]"
}

// peek is infer for places that only look at a slice or a struct, and keep nothing.
func (c Ctx) peek(e Expr) (Term, Value) {
	c.Peek = true
	return c.infer(e)
}

// infer works out the type of e, and refuses to take out what can't be shared.
func (c Ctx) infer(e Expr) (Term, Value) {
	peek := c.Peek
	c.Peek = false
	c.Looks = peek
	t, ty := c.inferExpr(e)
	if isArray(ty) {
		t = c.quote(wholeArray(eval(c.Env, t), ty))
	}
	if !peek && isFunc(ty) {
		c.mayHave(e.Pos(), eval(c.Env, t), ty)
	}
	if peek || c.Spec || !c.Pure && !c.Owner {
		return t, ty
	}
	switch e := e.(type) {
	case *Ident:
		if i := c.lookup(e.Name); i >= 0 && c.Locals[i].Borrow != "" {
			fail(e.At, "%s is only borrowed, because the contract says %s(%s), so it can't be kept or passed on as it is. Copy it first", e.Name, c.Locals[i].Borrow, e.Name)
		}
	case *Sel:
		if c.Grows[e.Name] && isMap(ty) {
			fail(e.At, "something writes to the map in %s, so it can't be taken out. Whoever has it could see it change", e.Name)
		}
		if c.Grows[e.Name] && isSlice(ty) {
			fail(e.At, "%s grows with append, so this slice can't be taken out. Whoever has it could see it change, or append over it", e.Name)
		}
	case *Call:
		if e.Bracket && lends(ty) && c.deep(e.Fn) {
			fail(e.Pos(), "something writes to the slices inside this, so one of them can't be taken out. Whoever has it could see it change")
		}
	case *Deref:
		if c.Grows["*"] && lends(ty) {
			fail(e.At, "something here writes to a slice or a map through a pointer to it, so what %s points to can't be taken out. Whoever has it could see it change", c.placeText(e.X))
		}
	default:
		return t, ty
	}
	if c.hasGrowing(ty) {
		fail(e.Pos(), "this would copy a %s, which has a slice that grows with append or a map that is written to, and the two would share its memory", c.show(ty))
	}
	return t, ty
}

// growing finds the fields that some func appends to, or that hold a slice or a map that it
// writes to.
func (ck *Checker) growing(decls []*Decl) {
	for _, d := range decls {
		for _, p := range d.TParams {
			visit(&Tuple{[]Expr{p.Type}}, func(n any) {
				if id, ok := n.(*Ident); ok {
					ck.InBrackets[id.Name] = true
				}
			})
		}
	}
	funcs := map[string][]*Decl{}
	for _, d := range decls {
		if d.Sort != "type" {
			name := d.Name
			if d.Method {
				name = name[strings.LastIndex(name, "."):]
			}
			funcs[name] = append(funcs[name], d)
		}
	}
	// inside marks the fields whose elements lead to e, as items in x.items[i].name.
	var inside func(e Expr, n int)
	inside = func(e Expr, n int) {
		switch e := e.(type) {
		case *Call:
			if e.Bracket {
				inside(e.Fn, n+1)
			}
		case *Part:
			inside(e.X, max(n, 1))
		case *Deref:
			if n > 0 {
				ck.Grows["*"] = true
			}
			if n > 1 {
				ck.Deep["*"] = true
			}
			inside(e.X, 0)
		case *Sel:
			if n > 0 {
				ck.Grows[e.Name] = true
			}
			if n > 1 {
				ck.Deep[e.Name] = true
			}
			inside(e.X, 0)
		}
	}
	added := func(x bool) int {
		if x {
			return 1
		}
		return 0
	}
	for _, d := range decls {
		if d.Body == nil {
			continue
		}
		// written reports whether something could be written through the name of a view.
		var written func(name string, slice bool) bool
		written = func(name string, slice bool) bool {
			found := false
			is := func(e Expr) bool {
				first := false // it's an element of name, or a part of it
				for {
					id, ok := e.(*Ident)
					if ok {
						return id.Name == name && (first || !slice)
					}
					_, first = e.(*Call)
					if _, part := e.(*Part); part {
						first = true
					}
					switch x := e.(type) {
					case *Sel:
						e = x.X
					case *Deref:
						e = x.X
					case *Part:
						e = x.X
					case *AddressOf:
						e = x.X
					case *Call:
						if !x.Bracket {
							return false
						}
						e = x.Fn
					default:
						return false
					}
				}
			}
			visit(d.Body, func(n any) {
				switch n := n.(type) {
				case *Store:
					found = found || is(n.Place)
				case *Range:
					if n.Value != nil && slice {
						if _, ok := from(n.Over, name); ok && n.Value.Name != name {
							found = found || written(n.Value.Name, true)
						}
					}
				case *Assign:
					for _, v := range n.Values {
						found = found || n.Define && is(v) && isPlace(v)
					}
				case *Call:
					if s, ok := n.Fn.(*Sel); ok && !n.Bracket {
						found = found || is(s.X) && ck.PointerMethods[s.Name]
					}
					for k, a := range n.Args {
						if id, ok := n.Fn.(*Ident); !n.Bracket && (!ok || id.Name != "len" && id.Name != "cap") {
							found = found || is(a)
							if x, ok := a.(*Ident); ok && slice && x.Name == name {
								for _, d := range funcs[typeText(n.Fn)] {
									found = found || k < len(d.Params) && borrowed(d, d.Params[k].Name) == "owns"
								}
							}
						}
					}
				}
			})
			return found
		}
		visit(d.Body, func(n any) {
			switch s := n.(type) {
			case *Store:
				inside(s.Place, added(appended(s.Value) != nil))
			case *Assign:
				for i, v := range s.Values {
					_, pointer := v.(*AddressOf)
					if !s.Define || i >= len(s.Names) || !written(s.Names[i].Name, !pointer) {
						continue
					}
					if a, ok := v.(*AddressOf); ok {
						inside(a.X, 1)
					} else if isPlace(v) {
						inside(v, 1)
					}
				}
			case *Range:
				if s.Value != nil && written(s.Value.Name, true) {
					for x := s.Over; ; {
						f, ok := x.(*Sel)
						if !ok {
							break
						}
						if holdsSlices(ck, decls, f.Name) {
							ck.Grows[f.Name], ck.Deep[f.Name] = true, true
						}
						break
					}
				}
			case *Call:
				if id, ok := s.Fn.(*Ident); ok && !s.Bracket && len(s.Args) == 2 && (id.Name == "delete" || id.Name == "copy") {
					inside(s.Args[0], 1)
				}
				if s.Bracket {
					break
				}
				name := typeText(s.Fn)
				k := 0
				if f, ok := s.Fn.(*Sel); ok {
					if ck.PointerMethods[f.Name] {
						inside(f.X, 0)
					}
					if funcs[name] == nil {
						name, k = "."+f.Name, 1
					}
				}
				for i, a := range s.Args {
					if p, ok := a.(*AddressOf); ok {
						inside(p.X, 1)
						continue
					}
					for _, f := range funcs[name] {
						if i+k >= len(f.Params) {
							continue
						}
						if _, pointer := f.Params[i+k].Type.(*Deref); !pointer && borrowed(f, f.Params[i+k].Name) == "owns" {
							inside(a, 1)
						}
					}
				}
			}
		})
	}
}

// holdsSlices reports whether a field called name could be a slice of slices, or a map.
func holdsSlices(ck *Checker, decls []*Decl, name string) bool {
	for _, d := range decls {
		for _, f := range d.Fields {
			if s, ok := f.X.(*Slice); ok && f.Name == name {
				if _, ok := s.Elem.(*Slice); ok {
					return true
				}
			}
		}
	}
	return false
}

func (c Ctx) hasGrowing(ty Value) bool {
	d, ok := ty.(VData)
	if !ok || !d.D.Struct {
		return false
	}
	for i, n := range d.D.Names {
		f := eval(d.Args, d.D.Cons[0].Fields[i])
		if lends(f) && c.Grows[n] || c.hasGrowing(f) {
			return true
		}
	}
	return false
}

// builtinCall recognises a call of one of Go's own funcs.
func (c Ctx) builtinCall(e Expr, name string) *Call {
	call, ok := e.(*Call)
	if !ok || call.Bracket {
		return nil
	}
	if id, ok := call.Fn.(*Ident); !ok || id.Name != name || c.lookup(name) >= 0 || c.Globals[name] != nil {
		return nil
	}
	return call
}

func appended(e Expr) *Call {
	call, ok := e.(*Call)
	if !ok || call.Bracket || len(call.Args) == 0 {
		return nil
	}
	if id, ok := call.Fn.(*Ident); !ok || id.Name != "append" {
		return nil
	}
	return call
}

// sameText reports whether two places are written the same way.
func sameText(a, b Expr) bool {
	switch a := a.(type) {
	case *Ident:
		b, ok := b.(*Ident)
		return ok && a.Name == b.Name
	case *Sel:
		b, ok := b.(*Sel)
		return ok && a.Name == b.Name && sameText(a.X, b.X)
	case *Deref:
		b, ok := b.(*Deref)
		return ok && sameText(a.X, b.X)
	}
	return false
}

// ---- make, append and slice literals, as values

// zero is the value that Go gives to a variable of this type at first. It is nil
// if there is none that meets what the type requires.
func (c Ctx) zero(ty Value) Value {
	switch t := ty.(type) {
	case VPrim:
		if isNum(t) {
			return VLit{int64(0)}
		}
		if isFloat(t) {
			return VLit{0.0}
		}
		if isComplex(t) {
			return VLit{complex(0, 0)}
		}
		switch t.Op {
		case "map":
			return prim("none", t.Args[0])
		case "bool":
			return VLit{false}
		case "string":
			return VLit{""}
		case "array":
			elem := c.zero(t.Args[0])
			if elem == nil {
				return nil
			}
			return VPrim{Op: "build", Args: []Value{t.Args[1], VLam{"i", func(Value) Value { return elem }}}}
		case "[]":
			return VPrim{Op: "build", Args: []Value{VLit{int64(0)}, VLam{"i", func(Value) Value { return prim("zero", t.Args[0]) }}}}
		case "*", fixedPtr, "error", "chan", "<-chan", "chan<-":
			return null(ty)
		case "sync.Mutex", "sync.RWMutex":
			return VPrim{Op: "unlocked"}
		}
		if isFunc(ty) {
			return null(ty)
		}
		if isIface(ty) {
			return null(ty)
		}
		if len(t.Args) == 0 {
			return prim("zero", ty)
		}
	case VPi:
		if isFunc(t) {
			c.hasImpure(token.NoPos)
			return null(ty)
		}
	case VData:
		if !t.D.Struct {
			return nil
		}
		v := VCon{C: t.D.Cons[0], Params: t.Args}
		for i := range t.D.Names {
			f := c.zero(eval(t.Args, t.D.Cons[0].Fields[i]))
			if f == nil {
				return nil
			}
			v.Args = append(v.Args, f)
		}
		for _, r := range t.D.requires(t.Args, v) {
			if !c.proves(r) {
				return nil
			}
		}
		return v
	}
	return nil
}

// makeSlice handles make([]T, n), make([]T, n, room) and make(map[K]V).
func (c Ctx) makeSlice(e *Call) (Term, Value) {
	if call, _ := c.makesChan(e); call != nil {
		if c.Spec || !c.Owner {
			fail(e.Pos(), "only a checked func can make a channel, and only in its body")
		}
		fail(e.Pos(), "give this channel a name first: ch := make(...)")
	}
	const how = "write make([]T, length), make([]T, length, capacity) or make(map[K]V)"
	if len(e.Args) == 0 {
		fail(e.Pos(), how)
	}
	t, _ := c.typ(e.Args[0])
	ty := eval(c.Env, t)
	if isMap(ty) && len(e.Args) <= 2 {
		if len(e.Args) == 2 {
			c.index(e.Args[1]) // only a hint, whatever it is
		}
		return c.quote(prim("empty", ty.(VPrim).Args[0])), ty
	}
	if len(e.Args) != 2 && len(e.Args) != 3 {
		fail(e.Pos(), how)
	}
	if !isSlice(ty) {
		fail(e.Args[0].Pos(), "make only works for slices and maps here")
	}
	elem := c.zero(ty.(VPrim).Args[0])
	n := c.index(e.Args[1])
	nv := eval(c.Env, n)
	if l, ok := nv.(VLit); elem == nil && !(ok && l.V == int64(0)) {
		fail(e.Args[0].Pos(), "make fills the slice with zeros, and %s has no zero value that is allowed", c.show(ty.(VPrim).Args[0]))
	} else if elem == nil {
		elem = prim("zero", ty.(VPrim).Args[0])
	}
	c.mustProve(e.Args[1].Pos(), "that this length isn't negative", prim("<=", VLit{int64(0)}, nv))
	if len(e.Args) == 3 {
		room := eval(c.Env, c.index(e.Args[2]))
		c.mustProve(e.Args[2].Pos(), "that this capacity is at least the length", prim("<=", nv, room))
	}
	return c.quote(VPrim{Op: "build", Args: []Value{nv, VLam{"i", func(Value) Value { return elem }}}}), ty
}

func appendValue(xs, x Value) Value {
	n := prim("len", xs)
	return VPrim{Op: "build", Args: []Value{prim("+", n, VLit{int64(1)}), VLam{"i", func(i Value) Value {
		return choose(prim("<", i, n), func() Value { return prim("at", xs, i) }, func() Value { return x })
	}}}}
}

// appendCall gives the value of append(xs, x, ...).
func (c Ctx) appendCall(e *Call) (Term, Value) {
	if len(e.Args) < 2 {
		fail(e.Pos(), "append needs a slice and at least one element")
	}
	t, ty := c.peek(e.Args[0])
	if !isSlice(ty) {
		fail(e.Args[0].Pos(), "append needs a slice, but this has type %s", c.show(ty))
	}
	v := eval(c.Env, t)
	if e.Spread {
		if len(e.Args) != 2 {
			fail(e.Pos(), "append takes a slice and then ys..., and nothing else")
		}
		if isString(c.typeAt(e.Args[1])) {
			fail(e.Args[1].Pos(), "append(xs, s...) doesn't work with a string yet. Write []byte(s)...")
		}
		in := c
		in.Peek = levels(ty) == 1
		more, from := in.infer(e.Args[1])
		c.fits(e.Args[1], from, ty)
		return c.quote(joined2(v, eval(c.Env, more))), ty
	}
	for _, x := range e.Args[1:] {
		v = appendValue(v, eval(c.Env, c.check(x, ty.(VPrim).Args[0])))
	}
	return c.quote(v), ty
}

// joined2 is ys after xs.
func joined2(xs, ys Value) Value {
	n := prim("len", xs)
	return VPrim{Op: "build", Args: []Value{prim("+", n, prim("len", ys)), VLam{"i", func(i Value) Value {
		return choose(prim("<", i, n), func() Value { return prim("at", xs, i) }, func() Value { return prim("at", ys, prim("-", i, n)) })
	}}}}
}

func (c Ctx) typeAt(e Expr) Value {
	_, ty := c.peek(e)
	return ty
}

// isNew reports whether e makes a slice or a map that nobody else has.
func isNew(e Expr) bool {
	switch e := e.(type) {
	case *SliceLit, *MapLit, *StructLit: // Names{"a"} looks like a struct
		return true
	case *Ident:
		return e.Name == "nil"
	case *Call:
		if isClone(e) {
			return true
		}
		if _, ok := e.Fn.(*Slice); ok && !e.Bracket { // []byte(s), which copies a string
			return true
		}
		id, ok := e.Fn.(*Ident)
		if ok && !e.Bracket && id.Name == "append" && len(e.Args) > 0 {
			return isNew(e.Args[0])
		}
		return ok && !e.Bracket && id.Name == "make"
	}
	return false
}

// appendsToNew reports whether nobody else has the slice that append gets.
func (c Ctx) appendsToNew(call *Call) bool {
	return isNew(call.Args[0]) || c.Owner && c.handedOver(call.Args[0])
}

// appendTo handles the value of place = append(place, x). It gives other values
// back as they are. The length can't wrap around, because append would panic.
func (c Ctx) appendTo(place, value Expr) (Ctx, Expr) {
	call := c.builtinCall(value, "append")
	if call == nil {
		return c, value
	}
	if !sameText(place, call.Args[0]) && c.appendsToNew(call) {
		t, ty := c.appendCall(call)
		return c, &Known{call.Pos(), eval(c.Env, t), ty}
	}
	if len(call.Args) == 0 || !sameText(place, call.Args[0]) {
		fail(call.Pos(), "append only works as x = append(x, ...), because it may write over what another slice shares")
	}
	if id, ok := place.(*Ident); ok {
		c.writable(id, "append to")
	}
	t, ty := c.appendCall(call)
	v := eval(c.Env, t)
	c = c.assume(prim("<", VLit{int64(0)}, prim("len", v)), true)
	return c, &Known{call.Pos(), v, ty}
}

// ---- Writing to elements

// writable makes sure that nobody else can see the elements of a variable, which is a
// slice or a map.
func (c Ctx) writable(id *Ident, what string) int {
	i := c.lookup(id.Name)
	if i < 0 {
		fail(id.At, "undefined variable: %s", id.Name)
	}
	l := c.Locals[i]
	if l.View != nil {
		return i // setView has the rest
	}
	kind := "slice"
	if isMap(l.Type) {
		kind = "map"
	}
	if !lends(l.Type) {
		fail(id.At, "can't %s this, because it has type %s", what, c.show(l.Type))
	}
	switch {
	case i < c.Literal:
		fail(id.At, "a func literal can't change %s, which belongs to the function around it", id.Name)
	case l.Borrow == "owns" && what == "append to":
		fail(id.At, "%s belongs to the caller, who wouldn't see what append adds", id.Name)
	case l.Borrow == "reads":
		fail(id.At, "this func may only read %s. To change its elements, it needs owns(%s) in its requires", id.Name, id.Name)
	case !l.New && l.Borrow == "":
		fail(id.At, "can't %s %s, because others may have it. Use a %s made here with make, or say owns(%s) in the requires", what, id.Name, kind, id.Name)
	}
	if at := c.escaped(id, l.At); at.IsValid() {
		fail(id.At, "can't %s %s any more, because it's used as a value%s, and whoever has it relies on it staying the same", what, id.Name, c.onLine(at))
	}
	return i
}

// escaped finds a use of a slice variable that may come before the write at id, and
// that lets somebody else have it. It goes by names, so it may see too many.
func (c Ctx) escaped(id *Ident, declared token.Pos) (found token.Pos) {
	type loop struct{ from, to token.Pos }
	var around []loop // the loops around the write that the variable was there before
	visit(c.Body, func(n any) {
		if f, ok := n.(*For); ok && f.At <= id.At && id.At <= f.Body.End && declared < f.At {
			around = append(around, loop{f.At, f.Body.End})
		}
	})
	before := func(at token.Pos) bool {
		if at < id.At {
			return true
		}
		for _, l := range around {
			if l.from <= at && at <= l.to {
				return true
			}
		}
		return false
	}
	note := func(at token.Pos) {
		if before(at) && !found.IsValid() {
			found = at
		}
	}
	isIt := func(e any) bool { x, ok := e.(*Ident); return ok && x.Name == id.Name }
	var walk func(n any)
	each := func(es []Expr) {
		for _, e := range es {
			walk(e)
		}
	}
	walk = func(n any) {
		if e, ok := n.(Expr); ok && c.Viewed[e] {
			return // it's another name for the same memory
		}
		switch n := n.(type) {
		case *Ident:
			if isIt(n) {
				note(n.At)
			}
		case *Assign:
			for i, v := range n.Values {
				target := i < len(n.Names) && n.Names[i].Name == id.Name
				if call := appended(v); call != nil && target && isIt(call.Args[0]) {
					each(call.Args[1:])
					continue
				}
				if target && !isNew(v) && n.At != declared && n.Names[i].At != declared && !c.Viewed[v] {
					note(n.At) // it may be somebody else's from here
				}
				walk(v)
			}
		case *StructLit: // not the names of the fields
			each(n.Values)
		case *Assert, *Promise, *Var: // erased, and a declaration
		case *For: // without what is erased
			walk(n.Init)
			walk(n.Cond)
			walk(n.Post)
			walk(n.Body)
		case *Binary:
			if (isIt(n.L) && isNil(n.R) || isNil(n.L) && isIt(n.R)) && (n.Op == token.EQL || n.Op == token.NEQ) {
				return
			}
			children(n, walk)
		case *Range:
			if isIt(n.Over) { // the value is read anew in each round
				if i := c.lookup(id.Name); i >= 0 && isMap(c.Locals[i].Type) {
					// It is looked at once more at the start of each round.
				} else if n.Value != nil && n.Value.Name != "_" && !c.Viewed[n.Over] && n.Loop.At <= id.At && id.At <= n.Loop.Body.End {
					found = n.Over.Pos()
				}
			} else {
				walk(n.Over)
			}
			walk(n.Loop)
		case *Call:
			name := ""
			if f, ok := n.Fn.(*Ident); ok {
				name = f.Name
			}
			switch {
			case n.Bracket && isIt(n.Fn):
				each(n.Args)
				return
			case name == "len" || name == "cap" || name == "copy" || name == "delete":
				for _, a := range n.Args {
					if !isIt(a) {
						walk(a)
					}
				}
				return
			}
			if f, ok := n.Fn.(*Sel); !ok || !isIt(f.X) || c.borrows(f, -1) == "" {
				walk(n.Fn)
			}
			for k, a := range n.Args {
				if p, ok := a.(*Part); ok && isIt(p.X) && c.borrows(n.Fn, k) != "" {
					children(p, func(x any) { // the call only borrows a part of it
						if x != p.X {
							walk(x)
						}
					})
				} else if !isIt(a) || c.borrows(n.Fn, k) == "" {
					walk(a)
				}
			}
		case *Go:
			for k, a := range n.Call.Args {
				if isIt(a) && c.borrows(n.Call.Fn, k) != "" {
					found = a.Pos() // the call may still be running
				}
			}
			walk(n.Call)
		case *Routine:
			visit(n.Body, func(m any) { // it may run at any time
				if isIt(m) {
					found = m.(*Ident).At
				}
			})
		default:
			children(n, walk)
		}
	}
	walk(c.Body)
	return found
}

// borrows says how a call borrows its argument k, if that's a slice or a map: owns, reads, or
// empty if it's just a value.
func (c Ctx) borrows(fn Expr, k int) string {
	says := func(g *Global) string {
		if g != nil && g.Decl != nil && borrowable(g.Decl, k) && c.looksAt(g, k) {
			return "reads"
		}
		if g == nil || g.Decl == nil || k >= len(g.Decl.Params) {
			return ""
		}
		switch g.Decl.Params[k].Type.(type) {
		case *Deref, *ChanType: // that is about memory, and not about a variable
			return ""
		case *Ident, *Sel:
			t := typeText(g.Decl.Params[k].Type)
			if g := c.Globals[t]; c.Enders[t] || g != nil && isIface(g.Val) { // owns(cancel) is a duty
				return ""
			}
		}
		return borrowed(g.Decl, g.Decl.Params[k].Name)
	}
	switch f := fn.(type) {
	case *Ident:
		return says(c.Globals[f.Name])
	case *Sel:
		if q := c.qualified(f); q != nil {
			return says(c.Globals[q.Name])
		}
		k++
		// Any method with this name could be the one that is called.
		how := ""
		for _, g := range c.Globals {
			if g.Decl == nil || !g.Decl.Method || !strings.HasSuffix(g.Decl.Name, "."+f.Name) {
				continue
			}
			switch h := says(g); {
			case h == "":
				return ""
			case how == "":
				how = h
			case how != h:
				how = "owns"
			}
		}
		return how
	}
	return ""
}

// borrowed says how a contract borrows the parameter called name, which may be a
// pointer too.
// borrowable reports whether a contract says nothing of parameter k.
func borrowable(d *Decl, k int) bool {
	return k >= len(d.Params) || borrowed(d, d.Params[k].Name) == ""
}

func borrowed(d *Decl, name string) string {
	how := ""
	for _, e := range conjuncts(d.Requires) {
		call, ok := e.(*Call)
		if !ok || len(call.Args) != 1 {
			continue
		}
		f, ok1 := call.Fn.(*Ident)
		x, ok2 := call.Args[0].(*Ident)
		if ok1 && ok2 && x.Name == name && (f.Name == "owns" || f.Name == "reads") {
			how = f.Name
		}
	}
	return how
}

// replaced is the slice xs with x at place i.
func replaced(xs, i, x Value) Value {
	return VPrim{Op: "build", Args: []Value{prim("len", xs), VLam{"j", func(j Value) Value {
		return choose(prim("==", j, i), func() Value { return x }, func() Value { return prim("at", xs, j) })
	}}}}
}

// putElement handles xs[i] = x, after the index was checked.
func (c Ctx) putElement(e *Call, t Term, next func(Ctx) Term) Term {
	if m, ty := c.peek(e.Fn); isMap(ty) {
		c.mayWriteMap(e.Fn)
		k := eval(c.Env, c.check(e.Args[0], ty.(VPrim).Args[0]))
		return c.newMap(e.Fn, c.putKey(e.Pos(), eval(c.Env, m), ty.(VPrim), k, eval(c.Env, t)), next)
	}
	if m, ty := c.peek(e.Fn); isArray(ty) {
		i := eval(c.Env, c.index(e.Args[0]))
		return c.put(e.Fn, c.quote(replaced(eval(c.Env, m), i, eval(c.Env, t))), next)
	}
	id, ok := e.Fn.(*Ident)
	if !ok || c.lookup(id.Name) >= 0 && c.Locals[c.lookup(id.Name)].View != nil {
		v, _ := c.viewOf(e)
		return next(c.setView(e.Pos(), v, eval(c.Env, t)))
	}
	k := c.writable(id, "write to")
	i := eval(c.Env, c.index(e.Args[0]))
	return c.newValue(k, replaced(c.Env[k], i, eval(c.Env, t)), next)
}

// newValue gives a variable another value.
func (c Ctx) newValue(k int, v Value, next func(Ctx) Term) Term {
	if to := c.Locals[k].View; to != nil {
		return next(c.setView(c.Locals[k].At, to, v))
	}
	t := c.quote(v)
	return TLet{[]Term{t}, next(c.add(c.Locals[k], v))}
}

// copyCall handles copy(to, from).
func (c Ctx) copyCall(e *Call, next func(Ctx) Term) Term {
	if len(e.Args) != 2 {
		fail(e.Pos(), "copy needs two slices")
	}
	id, ok := e.Args[0].(*Ident)
	if !ok {
		fail(e.Args[0].Pos(), "copy can only write to a variable for now")
	}
	k := c.writable(id, "copy to")
	t, ty := c.peek(e.Args[1])
	c.fits(e.Args[1], ty, c.Locals[k].Type)
	to, from := c.Env[k], eval(c.Env, t)
	if v := c.Locals[k].View; v != nil {
		to = c.viewed(e.Pos(), v)
	}
	if c.proves(prim("==", prim("len", to), prim("len", from))) {
		return c.newValue(k, from, next)
	}
	return c.newValue(k, VPrim{Op: "build", Args: []Value{prim("len", to), VLam{"i", func(i Value) Value {
		return choose(prim("<", i, prim("len", from)), func() Value { return prim("at", from, i) }, func() Value { return prim("at", to, i) })
	}}}}, next)
}

// keepsLength reports whether a loop only changes the elements of a variable.
func keepsLength(s *For, name string) bool {
	keeps := true
	visit(s, func(n any) {
		if a, ok := n.(*Assign); ok {
			for _, id := range a.Names {
				keeps = keeps && id.Name != name
			}
		}
	})
	return keeps
}

// ---- Walking over syntax

// visit calls f for everything in a piece of syntax.
func visit(n any, f func(any)) {
	var walk func(any)
	walk = func(n any) {
		f(n)
		children(n, walk)
	}
	walk(n)
}

// children calls f for each Expr and Stmt directly inside n.
func children(n any, f func(any)) {
	var fields func(v reflect.Value)
	fields = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if v.Kind() == reflect.Interface {
				v = v.Elem()
			}
			if v.Kind() == reflect.Pointer && v.Elem().Kind() == reflect.Struct {
				f(v.Interface())
			}
		case reflect.Slice:
			for i := range v.Len() {
				fields(v.Index(i))
			}
		case reflect.Struct:
			for i := range v.NumField() {
				if v.Type().Field(i).IsExported() {
					fields(v.Field(i))
				}
			}
		}
	}
	switch n.(type) {
	case *Known, *Lit, *assume, *computed, nil:
		return
	}
	v := reflect.ValueOf(n)
	if v.Kind() == reflect.Pointer && !v.IsNil() {
		fields(v.Elem())
	}
}
