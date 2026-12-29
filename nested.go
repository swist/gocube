package main

// nested.go: who keeps a slice, and slices in slices.
//
//	board := [][]string{{"_", "_"}, {"_", "_"}}
//	board[0][1] = "X"
//
// Writing to an element of an element is only fine if nobody else has that inner slice. So
// if a func does that somewhere, each slice that goes into board has to be new, or handed
// over, and none can be taken out as a value.
//
// It also finds out which slices and maps a func only looks at. A checked func doesn't have
// to say requires reads(xs) for those.

import (
	"go/token"
	"slices"
)

// levels says how many slices there are around each other in a type.
func levels(ty Value) int {
	if !lends(ty) {
		return 0
	}
	args := ty.(VPrim).Args
	return 1 + levels(args[len(args)-1])
}

// from says how e is reached from the variable called name: by how many indexes.
func from(e Expr, name string) (depth int, ok bool) {
	switch e := e.(type) {
	case *Ident:
		return 0, e.Name == name
	case *Part:
		return from(e.X, name)
	case *Call:
		if e.Bracket && len(e.Args) == 1 {
			depth, ok = from(e.Fn, name)
			return depth + 1, ok
		}
	}
	return 0, false
}

// keptIn finds a place where the slice or the map in a variable, or one inside it, is used as
// a value, so that somebody could still have it later. n is how many levels it has.
func (c Ctx) keptIn(body any, name string, n int) (found token.Pos) {
	seen := map[string]bool{name: true}
	var walk func(any)
	note := func(e Expr) {
		if !found.IsValid() {
			found = e.Pos()
		}
	}
	indexes := func(e Expr) {
		for {
			switch x := e.(type) {
			case *Part:
				for _, i := range []Expr{x.From, x.To, x.Max} {
					if i != nil {
						walk(i)
					}
				}
				e = x.X
			case *Call:
				walk(x.Args[0])
				e = x.Fn
			default:
				return
			}
		}
	}
	// look is for an expression that nobody keeps.
	look := func(e Expr) {
		if _, ok := from(e, name); ok {
			indexes(e)
		} else {
			walk(e)
		}
	}
	other := func(id *Ident, k int, in any) {
		if k > 0 && !seen[id.Name] {
			seen[id.Name] = true
			if at := c.keptIn(in, id.Name, k); at.IsValid() && !found.IsValid() {
				found = at
			}
		}
	}
	walk = func(m any) {
		if e, ok := m.(Expr); ok {
			if k, ok := from(e, name); ok {
				if k < n {
					note(e)
				}
				indexes(e)
				return
			}
		}
		switch m := m.(type) {
		case *Assert, *Promise, nil:
		case *Assign:
			for i, v := range m.Values {
				k, ok := from(v, name)
				if to := i < len(m.Names) && m.Names[i].Name == name; to {
					if call := appended(v); call != nil && sameText(call.Args[0], m.Names[i]) {
						for _, a := range call.Args[1:] {
							walk(a)
						}
						continue
					} else if ok && k == 0 {
						indexes(v)
						continue
					}
				}
				if ok && m.Define && i < len(m.Names) {
					other(m.Names[i], n-k, body)
					indexes(v)
					continue
				}
				walk(v)
			}
		case *StructLit:
			for _, v := range m.Values {
				walk(v)
			}
		case *Store:
			if _, ok := from(m.Place, name); ok {
				indexes(m.Place)
				if call := appended(m.Value); call != nil && sameText(call.Args[0], m.Place) {
					for _, a := range call.Args[1:] {
						walk(a)
					}
					return
				}
			} else {
				walk(m.Place)
			}
			walk(m.Value)
		case *AddressOf:
			look(m.X)
		case *For:
			walk(m.Init)
			walk(m.Cond)
			walk(m.Post)
			walk(m.Body)
		case *Range:
			if k, ok := from(m.Over, name); ok {
				indexes(m.Over)
				if m.Value != nil {
					other(m.Value, n-k-1, m.Loop.Body)
				}
			} else {
				walk(m.Over)
			}
			walk(m.Loop)
		case *Binary:
			if (m.Op == token.EQL || m.Op == token.NEQ) && (isNil(m.L) || isNil(m.R)) {
				look(m.L)
				look(m.R)
				return
			}
			children(m, walk)
		case *Call:
			builtin := ""
			if f, ok := m.Fn.(*Ident); ok && !m.Bracket && c.Globals[f.Name] == nil {
				builtin = f.Name
			}
			walk(m.Fn)
			for i, a := range m.Args {
				k, ok := from(a, name)
				switch {
				case !ok:
					walk(a)
				case builtin == "len" || builtin == "cap" || builtin == "delete" || builtin == "copy" && (i == 0 || k == n-1):
					indexes(a)
				case !m.Bracket && c.borrows(m.Fn, i) != "":
					indexes(a)
				default:
					walk(a)
				}
			}
		case *Go, *Routine, *FuncLit:
			visit(m, func(x any) {
				if id, ok := x.(*Ident); ok && id.Name == name {
					note(id)
				}
			})
		default:
			children(m, walk)
		}
	}
	walk(body)
	return found
}

// looksAt reports whether a func only looks at a parameter that is a slice or a map, although
// its contract doesn't say so.
func (c Ctx) looksAt(g *Global, k int) bool {
	d := g.Decl
	if d.Any && k >= len(d.Params)-1 {
		return true // as fmt.Println does, see std/fmt.cube
	}
	if d.Kind != "checked" || d.Body == nil || k >= len(d.Params) {
		return false
	}
	key := param{d, k}
	if known, ok := c.LooksAt[key]; ok {
		return known
	}
	c.LooksAt[key] = true // for calls of itself
	ty := g.Type
	for range k {
		pi, ok := ty.(VPi)
		if !ok {
			return false
		}
		ty = pi.Cod(VLit{false})
	}
	pi, ok := ty.(VPi)
	n := 0
	if ok {
		n = levels(pi.Dom)
	}
	name := d.Params[k].Name
	set := false
	visit(d.Body, func(m any) {
		if s, ok := m.(*Assign); ok {
			set = set || slices.ContainsFunc(s.Names, func(id *Ident) bool { return id.Name == name })
		}
	})
	c.LooksAt[key] = n > 0 && !set && len(d.TParams) == 0 && !c.keptIn(d.Body, name, n).IsValid()
	return c.LooksAt[key]
}

type param struct {
	d *Decl
	k int
}

// depth says how deep something in this func writes into a variable: 1 for xs[i] = x, 2 for
// xs[i][j] = x, and 0 if nothing does.
func (c Ctx) depth(name string, seen map[string]bool) (most int) {
	if name == "" || seen[name] {
		return 0
	}
	seen[name] = true
	defer delete(seen, name)
	is := func(k int, ok bool, more int) {
		if ok {
			most = max(most, k+more)
		}
	}
	through := func(e Expr) { // e is written to, and could be a field of an element
		for {
			switch x := e.(type) {
			case *Sel:
				e = x.X
				continue
			case *Deref:
				e = x.X
				continue
			}
			break
		}
		k, ok := from(e, name)
		is(k, ok, 0)
	}
	visit(c.Body, func(m any) {
		switch m := m.(type) {
		case *Store:
			through(m.Place)
			if appended(m.Value) != nil {
				k, ok := from(m.Place, name)
				is(k, ok, 1)
			} else if f, ok := m.Place.(*Sel); ok && c.Deep[f.Name] {
				k, ok := from(m.Value, name)
				is(k, ok, 2)
			}
		case *StructLit:
			for i, v := range m.Values {
				if i < len(m.Names) && c.Deep[m.Names[i].Name] {
					k, ok := from(v, name)
					is(k, ok, 2)
				}
			}
		case *AddressOf:
			through(m.X)
		case *Assign:
			for i, v := range m.Values {
				if k, ok := from(v, name); ok && i < len(m.Names) && m.Names[i].Name != name {
					if d := c.depth(m.Names[i].Name, seen); d > 0 {
						is(k, true, d)
					}
				}
			}
		case *Range:
			if k, ok := from(m.Over, name); ok && m.Value != nil {
				if d := c.depth(m.Value.Name, seen); d > 0 {
					is(k+1, true, d)
				}
			}
		case *Call:
			for i, a := range m.Args {
				f, _ := m.Fn.(*Ident)
				if k, ok := from(a, name); ok && !m.Bracket && (c.borrows(m.Fn, i) == "owns" || f != nil && f.Name == "copy" && i == 0) {
					is(k, true, 1)
				}
			}
		}
	})
	return most
}

// deep reports whether something writes to the inner slices of a place.
func (c Ctx) deep(e Expr) bool {
	name := rootName(e)
	if name != "" && name[0] == '.' {
		return c.Deep[name[1:]]
	}
	return c.depth(name, map[string]bool{}) > 1
}

// allNew makes sure that nobody else has the slices inside e, which goes to a place where
// something writes to those. n is how many levels e has.
func (c Ctx) allNew(e Expr, n int) {
	if n < 2 {
		return
	}
	switch x := e.(type) {
	case *SliceLit:
		for _, v := range x.Vals {
			c.own(v, n-1)
		}
		return
	case *Elided:
		for _, v := range x.Vals {
			c.own(v, n-1)
		}
		return
	case *MapLit:
		for _, v := range x.Vals {
			c.own(v, n-1)
		}
		return
	case *Ident:
		if x.Name == "nil" || c.lookup(x.Name) >= 0 && c.deep(x) {
			return // what went into x was looked at then
		}
	case *Call:
		if call := appended(x); call != nil && !x.Spread {
			for _, a := range x.Args[1:] {
				c.own(a, n-1)
			}
			return
		}
		if isNew(x) {
			return
		}
	case *Known:
		return
	}
	fail(e.Pos(), "something writes to the slices inside this, so all of them have to be new: make(...), a literal, or variables that aren't used again")
}

// own makes sure that e is a slice with n levels that nobody else has.
func (c Ctx) own(e Expr, n int) {
	if _, ok := e.(*Elided); !ok && !c.handedOver(e) {
		fail(e.Pos(), "something writes to this inner slice, so it has to be new: make(...), a literal, or a variable that isn't used again")
	}
	c.allNew(e, n)
}
