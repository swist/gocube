package main

// views.go: two names for the same memory.
//
//	item := &list.Items[i]     item.Done = true changes list too
//	b := a[1:3]                b[0] = 5 changes a[1]
//
// item and b hold nothing by themselves. They are a way to get to a part of something else,
// and each use of them goes there. So there is only ever one place that says what is in
// memory, and nothing to keep in step.
//
// A call that wants owns(item) gets just that part: it's cut out before the call, and put
// back after it. In between, nobody has the rest.

import (
	"fmt"
	"go/token"
	"slices"
	"strings"
)

// hop leads from a value to a part of it.
type hop struct {
	field     string // if it's a field
	index     Value  // if it's an element
	from, len Value  // if it's a part of a slice or an array
	slice     bool   // it's inside a slice, which can be replaced by another one
}

// alias is a way to the memory of something else. It never changes once it's made.
type alias struct {
	id   int    // the variable that it's in,
	ptr  Value  // or a pointer to the memory that it's in,
	cell int    // and the ID of that memory
	path []hop  // from there
	dead string // why it can't be used any more
	name string // of the variable

	fixed Value // the type of ptr, if nobody ever writes there
}

// pointed is a pointer into something.
type pointed struct {
	ptr  Value
	elem Value
	view *alias
}

func (v *alias) crosses() bool {
	return slices.ContainsFunc(v.path, func(s hop) bool { return s.slice })
}

func (v *alias) add(s ...hop) *alias {
	out := *v
	out.path = slices.Concat(v.path, s)
	return &out
}

// ---- Finding a place

// viewOf finds out where a place is, and what type it has.
func (c Ctx) viewOf(e Expr) (*alias, Value) {
	through := func(x Expr) (*alias, Value) {
		t, ty := c.peek(x)
		if !isPointer(ty) {
			return nil, nil
		}
		p := eval(c.Env, t)
		if v := c.pointedAt(p); v != nil {
			return v.view, v.elem
		}
		if isFixed(ty) {
			return &alias{ptr: p, fixed: ty, name: c.show(p)}, ty.(VPrim).Args[0]
		}
		i := c.find(p)
		if i < 0 {
			c.load(x, p, ty) // reports it
		}
		return &alias{ptr: p, cell: c.Held[i].ID, name: c.show(p)}, ty.(VPrim).Args[0]
	}
	switch e := e.(type) {
	case *Ident:
		i := c.lookup(e.Name)
		if i < 0 {
			c.infer(e) // reports it
			fail(e.At, "this isn't a variable")
		}
		if i < c.Literal {
			fail(e.At, "a func literal can't share the memory of %s, which belongs to the function around it", e.Name)
		}
		l := c.Locals[i]
		if l.View != nil {
			return l.View, l.Type
		}
		return &alias{id: l.ID, name: e.Name}, l.Type
	case *Deref:
		return through(e.X)
	case *Sel:
		c.promote(e)
		v, ty := through(e.X)
		if v == nil {
			v, ty = c.viewOf(e.X)
		}
		d, ok := ty.(VData)
		if !ok || !d.D.Struct || d.D.field(e.Name) < 0 {
			c.infer(e)
			fail(e.At, "this isn't a field of a struct")
		}
		return v.add(hop{field: e.Name}), eval(d.Args, d.D.Cons[0].Fields[d.D.field(e.Name)])
	case *Call:
		if !e.Bracket || len(e.Args) != 1 {
			break
		}
		v, ty := c.viewOf(e.Fn)
		if isMap(ty) {
			fail(e.Pos(), "Go has no address for an element of a map")
		}
		if !isList(ty) {
			break
		}
		i := eval(c.Env, c.index(e.Args[0]))
		tooFar(e.Args[0].Pos(), i, ty)
		c.inside(e.Args[0].Pos(), i, c.viewed(e.Pos(), v))
		return v.element(i, isSlice(ty)), ty.(VPrim).Args[0]
	case *Part:
		v, ty := c.viewOf(e.X)
		if !isList(ty) {
			break
		}
		return c.partView(e, v, ty)
	}
	fail(e.Pos(), "this has no address that can be used here")
	return nil, nil
}

func (v *alias) element(i Value, slice bool) *alias {
	if n := len(v.path); n > 0 && v.path[n-1].from != nil {
		out := *v
		out.path = append(slices.Clone(v.path[:n-1]), hop{index: prim("+", v.path[n-1].from, i), slice: v.path[n-1].slice})
		return &out
	}
	return v.add(hop{index: i, slice: slice})
}

// partView is where xs[i:j] is, if xs is at v. Up to the end of the memory there, j can be
// more than len(xs).
func (c Ctx) partView(e *Part, v *alias, ty Value) (*alias, Value) {
	xs := c.viewed(e.At, v)
	zero := Value(VLit{int64(0)})
	from, to := zero, prim("len", xs)
	room, start := to, zero
	n := len(v.path)
	inside := n > 0 && v.path[n-1].from != nil
	if inside {
		start = v.path[n-1].from
		whole := *v
		whole.path = v.path[:n-1]
		room = prim("-", prim("len", c.viewed(e.At, &whole)), start)
		v = &whole
	}
	if e.From != nil {
		from = eval(c.Env, c.index(e.From))
		c.mustProve(e.From.Pos(), "that this isn't negative", prim("<=", zero, from))
	}
	if e.To != nil {
		to = eval(c.Env, c.index(e.To))
	}
	c.mustProve(e.At, "that this part doesn't end before it begins", prim("<=", from, to))
	if e.To != nil {
		c.mustProve(e.To.Pos(), "that this part ends inside", prim("<=", to, room))
	}
	if e.Max != nil {
		fail(e.Max.Pos(), "a part with a capacity of its own can't be written to yet")
	}
	slice := isSlice(ty)
	if inside {
		slice = c.sliceAt(v)
	}
	return v.add(hop{from: prim("+", start, from), len: prim("-", to, from), slice: slice}), prim("[]", ty.(VPrim).Args[0])
}

// sliceAt reports whether v leads to a slice, and not to an array.
func (c Ctx) sliceAt(v *alias) bool {
	_, ty := c.root(token.NoPos, v)
	_, ty = c.follow(nil, ty, v.path)
	return isSlice(ty)
}

func (c Ctx) pointedAt(p Value) *pointed {
	for i := range c.Views {
		if equal(c.level(), c.Views[i].ptr, p) {
			return &c.Views[i]
		}
	}
	return nil
}

// ---- Reading and writing

// root is what is in the variable or the memory that v is a part of.
func (c Ctx) root(at token.Pos, v *alias) (val, ty Value) {
	if v.dead != "" {
		fail(at, "this can't be used any more, because %s", v.dead)
	}
	if v.ptr == nil {
		i := c.current(v.id)
		if v.id < c.Literal {
			fail(at, "this shares memory with %s, which belongs to the function around this func literal", v.name)
		}
		if to := c.Given[c.Locals[i].At]; to.IsValid() && to < at {
			fail(at, "a struct has this slice%s, so get to it from there", c.onLine(to))
		}
		return c.Env[i], c.Locals[i].Type
	}
	if v.fixed != nil {
		return c.readFixed(at, v.ptr, v.fixed), v.fixed.(VPrim).Args[0]
	}
	i := c.find(v.ptr)
	if i < 0 {
		c.notHeld(at, v.ptr, "that "+v.name+" may be read here")
	}
	m := c.Held[i]
	if !v.fits(m.Type) { // in code that never runs, all pointers can be proved to be the same
		c.notHeld(at, v.ptr, "that "+v.name+" may be read here")
	}
	c.isThere(at, m, "that "+v.name+" may be read here")
	if m.ID != v.cell && v.crosses() {
		fail(at, "this is a part of %s, and somebody else had that since. It may have another slice by now, so look it up again", v.name)
	}
	c.used(m, false)
	return m.Val, m.Type
}

func (v *alias) fits(ty Value) bool {
	if len(v.path) == 0 {
		return true
	}
	d, ok := ty.(VData)
	if f := v.path[0].field; f != "" {
		return ok && d.D.field(f) >= 0
	}
	return !ok
}

// follow goes along a path. If val is nil, it's only about the type.
func (c Ctx) follow(val, ty Value, path []hop) (Value, Value) {
	for _, s := range path {
		switch {
		case s.field != "":
			d := ty.(VData)
			k := d.D.field(s.field)
			if ty = eval(d.Args, d.D.Cons[0].Fields[k]); val != nil {
				val = structField(d.D, d.Args, k, val)
			}
		case s.index != nil:
			if ty = ty.(VPrim).Args[0]; val != nil {
				val = prim("at", val, s.index)
			}
		default:
			ty = prim("[]", ty.(VPrim).Args[0])
			if val != nil {
				val = partOf(val, s.from, prim("+", s.from, s.len), ty)
			}
		}
		if isArray(ty) && val != nil {
			val = wholeArray(val, ty)
		}
	}
	return val, ty
}

func (c Ctx) viewed(at token.Pos, v *alias) Value {
	val, ty := c.root(at, v)
	val, _ = c.follow(val, ty, v.path)
	return val
}

// changed is val, with new at the end of the path.
func (c Ctx) changed(at token.Pos, val, ty Value, path []hop, new Value) Value {
	if len(path) == 0 {
		return new
	}
	s := path[0]
	part, pty := c.follow(val, ty, path[:1])
	new = c.changed(at, part, pty, path[1:], new)
	switch {
	case s.field != "":
		d := ty.(VData)
		out := VCon{C: d.D.Cons[0], Params: d.Args}
		for i, n := range d.D.Names {
			if n == s.field {
				c.keeps(d.D, n, pty, new)
				out.Args = append(out.Args, new)
			} else {
				out.Args = append(out.Args, structField(d.D, d.Args, i, val))
			}
		}
		for _, r := range d.D.requires(d.Args, out) {
			c.mustProve(at, "what "+d.D.Name+" requires, after this assignment", r)
		}
		return out
	case s.index != nil:
		return replaced(val, s.index, new)
	}
	return VPrim{Op: "build", Args: []Value{prim("len", val), VLam{"i", func(i Value) Value {
		old := func() Value { return prim("at", val, i) }
		return choose(prim("<", i, s.from), old, func() Value {
			return choose(prim("<", i, prim("+", s.from, s.len)), func() Value { return prim("at", new, prim("-", i, s.from)) }, old)
		})
	}}}}
}

// setView puts new where v leads to.
func (c Ctx) setView(at token.Pos, v *alias, new Value) Ctx {
	val, ty := c.root(at, v)
	if v.fixed != nil {
		c.noFixedWrite(at, v.ptr)
	}
	if v.ptr != nil {
		i := c.owned(&Known{At: at}, v.ptr, ty)
		c.growsAlong(at, false, v.path)
		val = c.changed(at, val, ty, v.path, new)
		c.Held = slices.Clone(c.Held)
		c.Held[i].Val = val
		return c
	}
	k := c.current(v.id)
	l := c.Locals[k]
	c.unshared(at, v.id)
	if isSlice(l.Type) && !l.New && l.Borrow != "owns" {
		fail(at, "can't write to %s, because others may have it. Use a slice made here with make, or say owns(%s) in the requires", l.Name, l.Name)
	}
	if isPointer(l.Type) {
		fail(at, "this can't be written to")
	}
	name := strings.TrimLeft(l.Name, "·")
	inner := l.New && c.depth(name, map[string]bool{}) > 1
	if inner && len(v.path) > 1 {
		if used := c.keptIn(c.Body, name, 1); used.IsValid() && used < at {
			fail(at, "can't write to this any more, because %s is used as a value%s, and whoever has it relies on it staying the same", name, c.onLine(used))
		}
	}
	c.growsAlong(at, inner, v.path)
	return c.add(l, c.changed(at, val, ty, v.path, new))
}

// growsAlong makes sure that the slices in fields on this path belong to nobody else.
func (c Ctx) growsAlong(at token.Pos, inner bool, path []hop) {
	for i, s := range path {
		if s.slice && i > 0 && path[i-1].field != "" && !c.Grows[path[i-1].field] {
			fail(at, "others may have the slice in %s, because nothing says that somebody writes to it. Write to it by its own name, as in x.%s[i] = ...", path[i-1].field, path[i-1].field)
		}
		if s.slice && i > 0 && path[i-1].index != nil && !(i > 1 && c.Deep[path[i-2].field]) && !(i == 1 && inner) {
			fail(at, "others may have this inner slice, because nothing here says where it's from. Use a variable that was filled here")
		}
	}
}

// unshared makes sure that nobody has the slice in a variable, or a part of it, as a value.
func (c Ctx) unshared(at token.Pos, id int) {
	see := func(l Local) {
		if i := c.lookup(l.Name); i < 0 || c.Locals[i].ID != l.ID {
			return
		}
		if !lends(l.Type) {
			return
		}
		if used := c.escaped(&Ident{At: at, Name: l.Name}, l.At); used.IsValid() {
			fail(at, "can't write to this any more, because %s is used as a value%s, and whoever has it relies on it staying the same", l.Name, c.onLine(used))
		}
	}
	seen := map[int]bool{}
	for i := len(c.Locals) - 1; i >= 0; i-- {
		l := c.Locals[i]
		if seen[l.ID] || l.Hidden {
			continue
		}
		seen[l.ID] = true
		if l.ID == id || l.View != nil && l.View.ptr == nil && l.View.id == id && l.View.dead == "" {
			see(l)
		}
	}
}

// ---- Making one

// writesTo reports whether something in the func could write to the elements of a variable.
func (c Ctx) writesTo(name string, seen map[string]bool) bool {
	if name == "" || seen[name] {
		return false
	}
	seen[name] = true
	found := false
	// at gives the variable or the field that e is an element or a part of, if it is.
	at := func(e Expr) bool {
		inside := false
		for {
			switch x := e.(type) {
			case *Call:
				if !x.Bracket {
					return false
				}
				e, inside = x.Fn, true
			case *Part:
				e, inside = x.X, true
			case *Sel:
				if inside && "."+x.Name == name {
					return true
				}
				e = x.X
			case *Deref:
				e = x.X
			case *Ident:
				return inside && x.Name == name
			default:
				return false
			}
		}
	}
	whole := func(e Expr) bool { return at(&Part{X: e}) }
	visit(c.Body, func(n any) {
		if found {
			return
		}
		switch n := n.(type) {
		case *Store:
			found = at(n.Place)
		case *AddressOf:
			found = at(n.X)
		case *Assign:
			for i, id := range n.Names {
				if i < len(n.Values) && n.Define && whole(n.Values[i]) {
					found = found || c.writesTo(id.Name, seen)
				}
				if i < len(n.Values) && !n.Define && id.Name == name && appended(n.Values[i]) != nil && !c.isWhole(name) {
					found = true // it may write behind the part
				}
			}
		case *Range:
			if n.Value != nil && whole(n.Over) {
				found = c.writesTo(n.Value.Name, seen)
			}
		case *Call:
			for k, a := range n.Args {
				f, builtin := n.Fn.(*Ident)
				if whole(a) && (!n.Bracket && c.borrows(n.Fn, k) == "owns" || builtin && f.Name == "copy" && k == 0) {
					found = true
				}
			}
			if s, ok := n.Fn.(*Sel); ok && !n.Bracket && at(s.X) && c.PointerMethods[s.Name] {
				found = true
			}
		}
	})
	return found
}

// isWhole reports whether a variable never gets a part of a slice.
func (c Ctx) isWhole(name string) bool {
	whole := true
	visit(c.Body, func(n any) {
		if s, ok := n.(*Assign); ok {
			for i, id := range s.Names {
				if i < len(s.Values) && id.Name == name {
					_, part := s.Values[i].(*Part)
					whole = whole && !part
				}
			}
		}
	})
	return whole
}

// rootName is the variable or the field that a slice comes from.
func rootName(e Expr) string {
	for {
		switch x := e.(type) {
		case *Call:
			if !x.Bracket {
				return ""
			}
			e = x.Fn
		case *Part:
			e = x.X
		case *Deref:
			e = x.X
		case *Sel:
			return "." + x.Name
		case *Ident:
			return x.Name
		default:
			return ""
		}
	}
}

// viewDecl handles b := a[1:3] and item := &list.Items[i]. For other declarations, and if
// nobody writes to any of it, it returns nil.
func (c Ctx) viewDecl(s *Assign, next func(Ctx) Term) Term {
	if !c.Owner || c.Spec || !s.Define || len(s.Names) != 1 || len(s.Values) != 1 || s.Names[0].Name == "_" {
		return nil
	}
	id := s.Names[0]
	if s.Type != nil {
		if t, _ := c.typ(s.Type); isIface(eval(c.Env, t)) {
			return nil // a copy goes in the interface
		}
	}
	switch x := s.Values[0].(type) {
	case *AddressOf:
		if !isPlace(x.X) {
			return nil
		}
		return c.hoist(x.X, false, func(c Ctx, place Expr) Term {
			c, p, ty := c.pointTo(place, id.Name)
			c.Viewed[x] = true
			v := c.target(id, true)
			v.Type, v.ID = ty, c.level()
			return next(c.add(v, p))
		})
	case *Part, *Ident, *Sel, *Call:
		if call := c.builtinCall(x, "make"); call != nil && len(call.Args) == 3 && c.hasPart(id.Name) {
			return c.roomy(id, call, next)
		}
		if !isPlace(x) {
			return nil
		}
		var ty Value
		over := x
		p, part := x.(*Part)
		if part {
			over = p.X
		}
		if try(func() { _, ty = c.peek(over) }) != nil || !isSlice(ty) && !(part && isArray(ty)) {
			return nil
		}
		from := rootName(x)
		i := c.lookup(from)
		shares := i >= 0 && c.Locals[i].View != nil
		if part && !shares {
			shares = isArray(ty) && i >= 0 && c.changesAnywhere(from)
		}
		if !shares && !c.writesTo(from, map[string]bool{}) && !c.writesTo(id.Name, map[string]bool{}) {
			return nil
		}
		if i >= 0 && isSlice(c.Locals[i].Type) && c.Locals[i].View == nil && !c.Locals[i].New && c.Locals[i].Borrow != "owns" {
			return nil
		}
		return c.hoist(x, false, func(c Ctx, place Expr) Term { return next(c.shareSlice(id, x, place)) })
	}
	return nil
}

// roomy handles s := make([]T, n, m), if there is an s[:k] too, which could go up to m.
func (c Ctx) roomy(id *Ident, call *Call, next func(Ctx) Term) Term {
	return c.hoistAll(call.Args[1:], func(c Ctx, args []Expr) Term {
		var all Value
		if try(func() {
			t, _ := c.makeSlice(&Call{Fn: call.Fn, Args: []Expr{call.Args[0], args[1]}, End: call.End})
			all = eval(c.Env, t)
		}) != nil {
			all = nil // the elements have no zero value
		}
		t, ty := c.makeSlice(&Call{Fn: call.Fn, Args: append([]Expr{call.Args[0]}, args...), End: call.End})
		if !isSlice(ty) {
			fail(call.Args[2].Pos(), "make takes two arguments for this")
		}
		now := eval(c.Env, t)
		v := c.target(id, true)
		if v.Type, v.New = ty, true; all != nil {
			g := Local{Name: "·" + id.Name, Type: ty, ID: c.level(), At: id.At, New: true, Hidden: true}
			c = c.add(g, all)
			v.View = &alias{id: g.ID, name: id.Name, path: []hop{{from: VLit{int64(0)}, len: prim("len", now), slice: true}}}
		}
		v.ID = c.level()
		return next(c.add(v, now))
	})
}

// hasPart reports whether name[i:j] is somewhere.
func (c Ctx) hasPart(name string) (found bool) {
	visit(c.Body, func(n any) {
		if p, ok := n.(*Part); ok {
			id, ok := p.X.(*Ident)
			found = found || ok && id.Name == name
		}
	})
	return found
}

func (c Ctx) changesAnywhere(name string) bool {
	_, changes := c.Assigned[name]
	return changes || c.writesTo(name, map[string]bool{})
}

// shareSlice declares id as another name for place, which was written as x.
func (c Ctx) shareSlice(id *Ident, x, place Expr) Ctx {
	to, ty := c.viewOf(place)
	c.Viewed[x], c.Viewed[place] = true, true
	if n := len(to.path); n == 0 || to.path[n-1].from == nil { // all of it, so it's a part too
		to = to.add(hop{from: VLit{int64(0)}, len: prim("len", c.viewed(id.At, to)), slice: true})
	}
	v := c.target(id, true)
	v.Type, v.ID, v.New, v.View = ty, c.level(), true, to
	return c.add(v, c.viewed(id.At, to))
}

// isPlace reports whether e could have an address.
func isPlace(e Expr) bool {
	switch e := e.(type) {
	case *Ident:
		return e.Name != "nil"
	case *Sel:
		return isPlace(e.X)
	case *Deref:
		return true
	case *Part:
		return isPlace(e.X)
	case *Call:
		return e.Bracket && len(e.Args) == 1 && isPlace(e.Fn)
	}
	return false
}

// pointTo gives a pointer to a place inside something else.
func (c Ctx) pointTo(place Expr, name string) (Ctx, Value, Value) {
	v, elem := c.viewOf(place)
	ty := prim("*", elem)
	if len(v.path) == 0 {
		if v.ptr != nil { // &*p
			return c, v.ptr, ty
		}
		fail(place.Pos(), "& doesn't work on this here. Copy it to a variable first")
	}
	c = c.hidden(name, ty)
	p := c.Env[c.level()-1]
	c = c.assume(prim("same", p, null(ty)), false)
	c.Views = append(c.Views[:len(c.Views):len(c.Views)], pointed{p, elem, v})
	return c, p, ty
}

// resliced handles s = s[i:j], and s = append(s, x) if s is a part of something. For other
// assignments it returns nil.
func (c Ctx) resliced(s *Assign, next func(Ctx) Term) Term {
	if !c.Owner || s.Define || len(s.Names) != 1 || len(s.Values) != 1 {
		return nil
	}
	i := c.lookup(s.Names[0].Name)
	if i < c.Literal || !isSlice(c.Locals[i].Type) || c.Locals[i].Borrow != "" {
		return nil
	}
	l := c.Locals[i]
	if p, ok := s.Values[0].(*Part); ok && p.Max == nil && (l.New || l.View != nil) {
		if x, ok := p.X.(*Ident); !ok || x.Name != l.Name {
			return nil
		}
		return c.hoist(p, false, func(c Ctx, x Expr) Term {
			c.Viewed[p], c.Viewed[x] = true, true
			if l.View == nil {
				c = c.ghost(l, i)
			}
			to, _ := c.viewOf(&Part{p.X, p.At, x.(*Part).From, x.(*Part).To, nil})
			now := c.Locals[c.current(l.ID)]
			now.View = to
			return next(c.add(now, c.viewed(p.At, to)))
		})
	}
	call := appended(s.Values[0])
	if call == nil || l.View == nil || len(call.Args) == 0 || !sameText(call.Args[0], s.Names[0]) {
		return nil
	}
	return c.hoistAll(call.Args[1:], func(c Ctx, args []Expr) Term {
		at := call.Pos()
		x := *call
		x.Args = append([]Expr{call.Args[0]}, args...)
		t, _ := c.appendCall(&x)
		v := eval(c.Env, t)
		c = c.assume(prim("<", VLit{int64(0)}, prim("len", v)), true)
		n := len(l.View.path)
		last := l.View.path[n-1]
		whole := *l.View
		whole.path = l.View.path[:n-1]
		room := prim("-", prim("len", c.viewed(at, &whole)), last.from)
		now := c.Locals[c.current(l.ID)]
		if c.proves(prim("<=", prim("len", v), room)) { // it writes over what is there
			c = c.setView(at, whole.add(hop{from: last.from, len: prim("len", v), slice: last.slice}), v)
			now.View = whole.add(hop{from: last.from, len: prim("len", v), slice: last.slice})
			return next(c.add(now, v))
		}
		if l.View.ptr != nil {
			fail(at, "append may write over what is behind this part of %s, or not. Copy it first", l.View.name)
		}
		now.View = nil
		c.unshared(at, l.View.id)
		c = c.kill(func(o *alias) bool { return o.ptr == nil && o.id == l.View.id }, fmt.Sprintf("append%s may have moved the slice to other memory, or not", c.onLine(at)))
		return next(c.add(now, v))
	})
}

// ghost gives the memory of a slice variable a name of its own, which stays when the
// variable gets another slice.
func (c Ctx) ghost(l Local, i int) Ctx {
	g := Local{Name: "·" + l.Name, Type: l.Type, ID: c.level(), At: l.At, New: l.New, Hidden: true}
	c = c.add(g, c.Env[i])
	c = c.reroot(l.ID, g.ID)
	l.View = &alias{id: g.ID, name: l.Name, path: []hop{{from: VLit{int64(0)}, len: prim("len", c.Env[i]), slice: true}}}
	return c.add(l, c.Env[i])
}

// reroot makes all views of one variable views of another.
func (c Ctx) reroot(old, to int) Ctx {
	return c.eachView(func(v *alias) *alias {
		if v.ptr != nil || v.id != old || !v.crosses() {
			return v
		}
		out := *v
		out.id = to
		return &out
	})
}

// kill makes views useless, and says why.
func (c Ctx) kill(which func(*alias) bool, why string) Ctx {
	return c.eachView(func(v *alias) *alias {
		if v.dead != "" || !which(v) {
			return v
		}
		out := *v
		out.dead = why
		return &out
	})
}

func (c Ctx) eachView(f func(*alias) *alias) Ctx {
	copied := false
	seen := map[int]bool{}
	for i := len(c.Locals) - 1; i >= 0; i-- {
		l := c.Locals[i]
		if seen[l.ID] {
			continue
		}
		seen[l.ID] = true
		if l.View == nil {
			continue
		}
		if v := f(l.View); v != l.View {
			if !copied {
				c.Locals, copied = slices.Clone(c.Locals), true
			}
			c.Locals[i].View = v
		}
	}
	for i, p := range c.Views {
		if v := f(p.view); v != p.view {
			c.Views = slices.Clone(c.Views)
			c.Views[i].view = v
		}
	}
	return c
}

// ---- Another slice in the same place

// replaces is called before place gets another value. Whoever has a part of a slice that
// is there now still has that. If append gives the value, nobody knows whether that is still
// the same memory.
func (c Ctx) replaces(place Expr, append *Call) Ctx {
	if !c.hasViews() {
		return c
	}
	var to *alias
	if try(func() { to, _ = c.viewOf(place) }) != nil {
		return c.kill((*alias).crosses, "another slice may be there by now")
	}
	if id, ok := place.(*Ident); ok { // the variable changes, and not what it's a part of
		to = &alias{id: c.Locals[c.lookup(id.Name)].ID}
	}
	if append != nil {
		return c.kill(func(v *alias) bool { return c.isBehind(v, to) >= 0 }, "append"+c.onLine(append.Pos())+" may have moved the slice to other memory, or not")
	}
	return c.replacesView(to)
}

// isBehind reports whether v leads through a slice that is in the place that to leads to, or
// deeper. If so, it gives the place of the step into that slice, and else -1.
func (c Ctx) isBehind(v, to *alias) int {
	if v.dead != "" || (v.ptr == nil) != (to.ptr == nil) || v.ptr == nil && v.id != to.id || v.ptr != nil && !equal(c.level(), v.ptr, to.ptr) {
		return -1
	}
	k := -1
	for i, s := range v.path {
		if i >= len(to.path) && s.slice {
			k = i
			break
		}
	}
	if k < 0 {
		return -1 // it's inside the same slice, or not in one
	}
	sure := true
	for i, s := range to.path {
		if s.field != v.path[i].field {
			return -1
		}
		if s.index != nil && v.path[i].index != nil && !equal(c.level(), s.index, v.path[i].index) {
			if c.proves(negate(prim("==", s.index, v.path[i].index))) {
				return -1
			}
			sure = sure && c.proves(prim("==", s.index, v.path[i].index))
		}
	}
	if !sure {
		return maybeBehind
	}
	return k
}

// maybeBehind is what isBehind says if that depends on an index.
const maybeBehind = 1 << 30

func (c Ctx) replacesView(to *alias) Ctx {
	ghosts := []*alias{}
	ids := []int{}
	var add []Local
	var vals []Value
	out := c.eachView(func(v *alias) *alias {
		k := c.isBehind(v, to)
		if k < 0 {
			return v
		}
		if k == maybeBehind {
			dead := *v
			dead.dead = "another slice may be there by now, or not"
			return &dead
		}
		base := *v
		base.path = v.path[:k]
		id := -1
		for i, g := range ghosts {
			if samePath(c.level(), g.path, base.path) {
				id = ids[i]
			}
		}
		if id < 0 {
			var val, ty Value
			if try(func() { val, ty = c.root(token.NoPos, &base); val, ty = c.follow(val, ty, base.path) }) != nil {
				dead := *v
				dead.dead = "another slice is there by now"
				return &dead
			}
			id = c.level() + len(add)
			owns := c.Grows[""]
			if k > 0 {
				owns = c.Grows[v.path[k-1].field]
			} else if v.ptr == nil {
				owns = c.Locals[c.current(v.id)].New
			}
			add = append(add, Local{Name: "·" + v.name, Type: ty, ID: id, New: owns, Hidden: true})
			vals = append(vals, val)
			ghosts, ids = append(ghosts, &base), append(ids, id)
		}
		return &alias{id: id, path: v.path[k:], name: v.name}
	})
	for i, l := range add {
		out = out.add(l, vals[i])
	}
	return out
}

func samePath(level int, a, b []hop) bool {
	return slices.EqualFunc(a, b, func(x, y hop) bool {
		return x.field == y.field && (x.index == nil) == (y.index == nil) && (x.index == nil || equal(level, x.index, y.index)) &&
			(x.from == nil) == (y.from == nil) && (x.from == nil || equal(level, x.from, y.from) && equal(level, x.len, y.len))
	})
}

func (c Ctx) hasViews() bool {
	return len(c.Views) > 0 || slices.ContainsFunc(c.Locals, func(l Local) bool { return l.View != nil })
}

// ---- Calls

// apart reports whether a and b surely have nothing in common.
func (c Ctx) apart(a, b *alias) bool {
	if (a.ptr == nil) != (b.ptr == nil) || a.ptr == nil && a.id != b.id || a.ptr != nil && !equal(c.level(), a.ptr, b.ptr) {
		return true
	}
	for i := range min(len(a.path), len(b.path)) {
		s, t := a.path[i], b.path[i]
		end := func(s hop) (Value, Value) {
			if s.index != nil {
				return s.index, prim("+", s.index, VLit{int64(1)})
			}
			return s.from, prim("+", s.from, s.len)
		}
		if s.field != "" || t.field != "" {
			if s.field != t.field {
				return true
			}
			continue
		}
		s1, s2 := end(s)
		t1, t2 := end(t)
		if s.index != nil && t.index != nil {
			if c.proves(negate(prim("==", s.index, t.index))) {
				return true
			}
			if equal(c.level(), s.index, t.index) {
				continue
			}
			return false
		}
		return c.proves(prim("<=", s2, t1)) || c.proves(prim("<=", t2, s1))
	}
	return false
}

// cutOut makes memory of its own for each part that a call gets a pointer to. The func that
// it returns puts all of it back.
func (c Ctx) cutOut(e *Call, id *Ident, args []argument, vals []Value) (Ctx, func(Ctx) Ctx) {
	var parts []*pointed
	var from []int
	for i, v := range vals {
		if len(c.Views) == 0 {
			break
		}
		if b, ok := v.(VPrim); ok && b.Op == "boxed" {
			v = b.Args[1]
			if c.Gave != nil && slices.ContainsFunc(*c.Gave, func(g given) bool { return equal(c.level(), g.ptr, v) }) {
				continue // it's not lent, but given away
			}
		}
		p := c.pointedAt(v)
		if p == nil || slices.ContainsFunc(parts, func(o *pointed) bool { return equal(c.level(), o.ptr, p.ptr) }) {
			continue
		}
		for k, o := range parts {
			if !c.apart(o.view, p.view) {
				fail(e.Pos(), "%s and %s may be the same memory, or have some in common, so %s can't get both", c.text(args[from[k]]), c.text(args[i]), id.Name)
			}
		}
		parts, from = append(parts, p), append(from, i)
	}
	if parts == nil {
		return c, func(c Ctx) Ctx { return c }
	}
	out := c
	out.Held = slices.Clone(c.Held)
	var roots []cell
	olds := make([]Value, len(parts))
	for k, p := range parts {
		olds[k] = c.viewed(args[from[k]].Pos(), p.view)
		m := cell{Ptr: p.ptr, Val: olds[k], Type: p.elem}
		if p.view.ptr != nil {
			root := c.Held[c.find(p.view.ptr)]
			m.Read, m.Readers = root.Read, root.Readers
			if i := slices.IndexFunc(out.Held, func(o cell) bool { return o.ID == root.ID }); i >= 0 {
				out.Held = slices.Delete(out.Held, i, i+1)
				roots = append(roots, root)
			}
		} else {
			c.notShown(e, args, from[k], p.view, id)
			l := c.Locals[c.current(p.view.id)]
			m.Read = isSlice(l.Type) && !l.New && l.Borrow != "owns"
		}
		c.Cells++
		m.ID = c.Cells
		out.Held = append(out.Held, m)
	}
	return out, func(c Ctx) Ctx {
		c.Held = slices.Clone(c.Held)
		news := make([]Value, len(parts))
		for k, p := range parts {
			i := slices.IndexFunc(c.Held, func(m cell) bool { return equal(c.level(), m.Ptr, p.ptr) })
			if i < 0 || c.Held[i].Frozen {
				fail(args[from[k]].Pos(), "%s keeps this pointer, or doesn't say that it gives it back. It leads into %s, so that isn't possible", id.Name, p.view.name)
			}
			news[k] = c.Held[i].Val
			c.Held = slices.Delete(c.Held, i, i+1)
		}
		c.Held = append(c.Held, roots...)
		for k, p := range parts {
			if !equal(c.level(), olds[k], news[k]) {
				c = c.setView(e.Pos(), p.view, news[k])
			}
		}
		return c
	}
}

func (c Ctx) text(a argument) string {
	if id, ok := a.Expr.(*Ident); ok {
		return id.Name
	}
	return "one pointer"
}

// notShown makes sure that a call that gets a part of a variable doesn't see it another way.
func (c Ctx) notShown(e *Call, args []argument, k int, v *alias, f *Ident) {
	for j, a := range args {
		if j == k {
			continue
		}
		visit(a.Expr, func(n any) {
			id, ok := n.(*Ident)
			if !ok {
				return
			}
			i := c.lookup(id.Name)
			if i < 0 || isPointer(c.Locals[i].Type) || !lends(c.Locals[i].Type) {
				return
			}
			if l := c.Locals[i]; l.ID == v.id || l.View != nil && l.View.ptr == nil && l.View.id == v.id {
				fail(id.At, "%s gets a pointer into %s too, so it could see this change", f.Name, v.name)
			}
		})
	}
}

// ---- Loops

// viewsInLoop gives the views that a loop starts with, which are the same in every round.
func (c Ctx) viewsInLoop(s *For, drop map[dropped]bool) Ctx {
	if !c.hasViews() {
		return c
	}
	const why = "a round of this loop may put another slice there"
	c.Locals, c.Views = slices.Clone(c.Locals), slices.Clone(c.Views)
	dead := func(v *alias) *alias {
		out := *v
		out.dead = why
		return &out
	}
	for i, l := range c.Locals {
		if l.View != nil && drop[dropped{loop: s, cell: l.ID, i: -4}] {
			c.Locals[i].View = dead(l.View)
		}
	}
	for i, p := range c.Views {
		if drop[dropped{loop: s, cell: -1 - i, i: -4}] {
			c.Views[i].view = dead(p.view)
		}
	}
	return c
}

// sameViews throws dropped if a round, which began with top, changed what the next one can
// know about them.
// throughViews says which variables a loop changes. If row is another name for grid[y], then
// row[x] = 1 changes grid, and row goes on to be that name.
func (c Ctx) throughViews(s *For, ids []int) (out []int) {
	add := func(id int) {
		if !contains(out, id) {
			out = append(out, id)
		}
	}
	for _, id := range ids {
		l := c.Locals[c.current(id)]
		if l.View == nil {
			add(id)
			continue
		}
		if l.View.ptr == nil && l.View.dead == "" {
			add(l.View.id)
		}
		if !keepsLength(s, l.Name) { // it's assigned to, and not only its elements
			add(id)
		}
	}
	return out
}

func (c Ctx) sameViews(s *For, top Ctx, ids []int) {
	same := func(id int, was, is *alias) {
		if was == nil || was.dead != "" {
			return
		}
		if was == is && was.ptr != nil && was.crosses() {
			if i := c.find(was.ptr); i < 0 || c.Held[i].ID != was.cell {
				is = nil
			}
		}
		if was != is {
			panic(dropped{loop: s, cell: id, i: -4})
		}
	}
	for i, p := range top.Views {
		same(-1-i, p.view, c.Views[i].view)
	}
	seen := map[int]bool{}
	for i := top.level() - 1; i >= 0; i-- {
		l := top.Locals[i]
		if seen[l.ID] || contains(ids, l.ID) {
			continue
		}
		seen[l.ID] = true
		k := c.current(l.ID)
		same(l.ID, l.View, c.Locals[k].View)
		if k != i && l.View == nil && !equal(c.level(), top.Env[i], c.Env[k]) {
			panic(dropped{loop: s, cell: l.ID, i: -3})
		}
	}
}

// sharedBy reports whether another variable leads to the same memory as l.
func (c Ctx) sharedBy(l Local) bool {
	found := false
	if l.View.ptr == nil && l.View.dead == "" {
		if root := c.Locals[c.current(l.View.id)]; !root.Hidden && c.usedAfter(&Ident{At: l.At, Name: root.Name}, root.At).IsValid() {
			return true
		}
	}
	c.eachView(func(v *alias) *alias {
		if v != l.View && v.dead == "" && !c.apart(v, l.View) {
			found = true
		}
		return v
	})
	return found
}

// noOverlap makes sure that a call that writes to the slice l doesn't get it a second time.
func (c Ctx) noOverlap(f *Ident, a argument, l Local) {
	of := func(l Local) *alias {
		if l.View != nil {
			return l.View
		}
		return &alias{id: l.ID}
	}
	if asLit(a.Expr) != nil {
		return // see sharedArgs
	}
	visit(a.Expr, func(n any) {
		id, ok := n.(*Ident)
		if !ok {
			return
		}
		if i := c.lookup(id.Name); i >= 0 && (lends(c.Locals[i].Type) || isPointer(c.Locals[i].Type)) {
			o := of(c.Locals[i])
			if p := c.pointedAt(c.Env[i]); p != nil {
				o = p.view
			}
			if !c.apart(o, of(l)) {
				fail(id.At, "%s writes to %s, and this may have some of the same memory", f.Name, l.Name)
			}
		}
	})
}

func (c Ctx) placeText(e Expr) string {
	switch e := e.(type) {
	case *Ident:
		return e.Name
	case *Sel:
		return c.placeText(e.X) + "." + e.Name
	case *Call:
		if id, ok := e.Args[0].(*Ident); ok {
			return c.placeText(e.Fn) + "[" + id.Name + "]"
		}
		return c.placeText(e.Fn) + "[...]"
	case *Deref:
		return c.placeText(e.X)
	}
	return "..."
}
