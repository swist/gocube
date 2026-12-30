package main

// strings.go: strings, and parts of strings and slices.
//
// A string is a value that never changes, and so is a part of one. The checker knows the
// length and the bytes of a constant, and that lengths add up.

import (
	"go/token"
	"strings"
)

// stringPrim works out len(s) and s[i], as far as they are known.
func stringPrim(op string, args []Value) Value {
	switch s := args[0].(type) {
	case VLit:
		text, ok := s.V.(string)
		if !ok {
			return nil
		}
		if op == "len" {
			return VLit{int64(len(text))}
		}
		if i, ok := args[1].(VLit); ok {
			if n := i.V.(int64); n >= 0 && n < int64(len(text)) {
				return VLit{int64(text[n])}
			}
		}
	case VPrim:
		switch {
		case s.Op == opaque+"join" && op == "len":
			return prim("+", prim("len", s.Args[0]), prim("len", s.Args[1]))
		case s.Op == opaque+"part" && op == "len":
			return prim("-", s.Args[2], s.Args[1])
		case s.Op == opaque+"part":
			return prim("at", s.Args[0], prim("+", s.Args[1], args[1]))
		case s.Op == opaque+"string" && op == "len":
			return prim("len", s.Args[0])
		}
	}
	return nil
}

// bytesOf is []byte(s).
func bytesOf(s Value) Value {
	return VPrim{Op: "build", Args: []Value{prim("len", s), VLam{"i", func(i Value) Value { return prim(cutTo+"uint8", prim("at", s, i)) }}}}
}

// inside makes sure that i is an index of xs.
func (c Ctx) inside(at token.Pos, i, xs Value) {
	c.mustProve(at, "that this index isn't negative", prim("<=", VLit{int64(0)}, i))
	c.mustProve(at, "that this index is below the length", prim("<", i, prim("len", xs)))
}

// part handles xs[i:j] for a string or a slice. In Go, j can go up to cap(xs). Nothing is
// known of what is there, so here it goes up to len(xs).
func (c Ctx) part(e *Part) (Term, Value) {
	in := c
	in.Peek = c.Spec || c.Looks
	t, ty := in.infer(e.X)
	if !isString(ty) && !isList(ty) {
		fail(e.X.Pos(), "[i:j] needs a slice or a string, but this has type %s", c.show(ty))
	}
	if isArray(ty) && !c.Spec && !c.Looks {
		if name := rootName(e.X); name == "" || c.lookup(name) < 0 || c.changesAnywhere(name) {
			fail(e.At, "this slice has the same memory as the array, which may change. Give it a name first, as in  part := a[i:j]  and use that")
		}
	}
	xs := eval(c.Env, t)
	from, to := Value(VLit{int64(0)}), prim("len", xs)
	if e.From != nil {
		from = eval(c.Env, c.index(e.From))
		c.mustProve(e.From.Pos(), "that this isn't negative", prim("<=", VLit{int64(0)}, from))
	}
	if e.To != nil {
		to = eval(c.Env, c.index(e.To))
	}
	c.mustProve(e.At, "that this part doesn't end before it begins", prim("<=", from, to))
	if e.To != nil {
		c.mustProve(e.To.Pos(), "that this part ends inside", prim("<=", to, prim("len", xs)))
	}
	if e.Max != nil {
		max := eval(c.Env, c.index(e.Max))
		c.mustProve(e.Max.Pos(), "that this is possible", both(prim("<=", to, max), prim("<=", max, prim("len", xs))))
	}
	out := partOf(xs, from, to, ty)
	if isArray(ty) {
		ty = prim("[]", ty.(VPrim).Args[0])
	}
	return c.quote(out), ty
}

func partOf(xs, from, to, ty Value) Value {
	if isString(ty) {
		if s, ok := xs.(VLit); ok {
			i, ok1 := from.(VLit)
			j, ok2 := to.(VLit)
			if ok1 && ok2 && 0 <= i.V.(int64) && i.V.(int64) <= j.V.(int64) && j.V.(int64) <= int64(len(s.V.(string))) {
				return VLit{s.V.(string)[i.V.(int64):j.V.(int64)]}
			}
		}
		return prim(opaque+"part", xs, from, to)
	}
	return VPrim{Op: "build", Args: []Value{prim("-", to, from), VLam{"i", func(i Value) Value { return prim("at", xs, prim("+", from, i)) }}}}
}

// assume is something that the checker knows by itself at this point.
type assume struct{ V func(Ctx) Value }

// rangeString rewrites a range over a string: it goes from one rune to the next, and each
// takes one up to four bytes.
func (c Ctx) rangeString(s *Range, over Value, next func(Ctx) Term) Term {
	at := s.Loop.At
	id := func(name string) *Ident { return &Ident{At: at, Name: name} }
	i := id("·at")
	zero := &Num{at, 0}
	val := func(c Ctx, x Expr) Value {
		c.Spec = true
		t, _ := c.infer(x)
		return eval(c.Env, t)
	}
	length := &Known{at, prim("len", over), vInt}
	after := func(c Ctx) Value { return prim(opaque+"next rune", over, val(c, i)) }
	list := []Stmt{&assume{func(c Ctx) Value {
		return both(prim("<", val(c, i), after(c)), prim("<=", after(c), prim("len", over)))
	}}}
	if s.Key != nil && s.Key.Name != "_" {
		list = append(list, &Assign{At: at, Define: true, Names: []*Ident{s.Key}, Values: []Expr{i}})
	}
	if s.Value != nil && s.Value.Name != "_" {
		rune := func(c Ctx) Value { return prim(opaque+"rune at", over, val(c, i)) }
		list = append(list, &assume{func(c Ctx) Value {
			return both(prim("<=", VLit{int64(0)}, rune(c)), prim("<=", rune(c), VLit{int64(0x10ffff)}))
		}}, &Assign{At: at, Define: true, Names: []*Ident{s.Value}, Values: []Expr{&computed{at, func(c Ctx) (Value, Value) { return rune(c), VPrim{Op: "int32"} }}}})
	}
	loop := *s.Loop
	loop.Init = &Assign{At: at, Define: true, Names: []*Ident{i}, Values: []Expr{zero}}
	loop.Cond = &Binary{at, token.LSS, i, length}
	loop.Post = &Assign{At: at, Names: []*Ident{i}, Values: []Expr{&computed{at, func(c Ctx) (Value, Value) { return after(c), vInt }}}}
	loop.Body = &Block{List: append(list, loop.Body), End: loop.Body.End}
	loop.Invariants = append([]Expr{&Binary{at, token.LAND, &Binary{at, token.LEQ, zero, i}, &Binary{at, token.LEQ, i, length}}}, s.Loop.Invariants...)
	return c.stmts([]Stmt{&loop}, next)
}

// computed is an expression that only the checker can write.
type computed struct {
	At token.Pos
	F  func(Ctx) (Value, Value)
}

func (e *computed) Pos() token.Pos { return e.At }

// ---- Text put together

// sameLetters compares two strings of which one was put together with +. What they both begin or
// end with can go: a+x == a+y says no more than x == y. It gives nil if nothing can go.
func sameLetters(a, b Value) Value {
	if !isJoin(a) && !isJoin(b) {
		x, ok1 := a.(VPrim)
		y, ok2 := b.(VPrim)
		if ok1 && ok2 && x.Op == opaque+"decimal" && y.Op == x.Op {
			return prim("==", x.Args[0], y.Args[0])
		}
		return nil
	}
	xs, ys := parts(a, nil), parts(b, nil)
	n := len(xs) + len(ys)
	size := lettersIn(xs) + lettersIn(ys)
	for _, last := range []bool{false, true} {
		at := func(vs []Value) (Value, []Value) {
			if last {
				return vs[len(vs)-1], vs[:len(vs)-1]
			}
			return vs[0], vs[1:]
		}
		for len(xs) > 0 && len(ys) > 0 {
			x, restX := at(xs)
			y, restY := at(ys)
			if identical(x, y) {
				xs, ys = restX, restY
				continue
			}
			s, ok1 := textOf(x)
			t, ok2 := textOf(y)
			if !ok1 || !ok2 {
				break
			}
			k := min(len(s), len(t))
			end := func(s string) (here, rest string) {
				if last {
					return s[len(s)-k:], s[:len(s)-k]
				}
				return s[:k], s[k:]
			}
			s1, s2 := end(s)
			t1, t2 := end(t)
			if s1 != t1 {
				return VLit{false}
			}
			put := func(rest []Value, s string) []Value {
				if s == "" {
					return rest
				}
				if last {
					return append(rest[:len(rest):len(rest)], VLit{s})
				}
				return append([]Value{VLit{s}}, rest...)
			}
			xs, ys = put(restX, s2), put(restY, t2)
		}
	}
	if len(xs) == 0 || len(ys) == 0 { // the rest of the other one is empty
		var all []Value
		for _, v := range append(xs, ys...) {
			if hasLetters(v) {
				return VLit{false}
			}
			all = append(all, prim("same", v, VLit{""}))
		}
		return both(all...)
	}
	if len(xs)+len(ys) == n && lettersIn(xs)+lettersIn(ys) == size {
		return nil
	}
	return prim("same", putTogether(xs), putTogether(ys))
}

func isJoin(v Value) bool { p, ok := v.(VPrim); return ok && p.Op == opaque+"join" }

func textOf(v Value) (string, bool) {
	l, ok := v.(VLit)
	if !ok {
		return "", false
	}
	s, ok := l.V.(string)
	return s, ok
}

// parts lists what was put together, without what is empty.
func parts(v Value, all []Value) []Value {
	if isJoin(v) {
		return parts(v.(VPrim).Args[1], parts(v.(VPrim).Args[0], all))
	}
	if s, ok := textOf(v); ok {
		if s == "" {
			return all
		}
		if n := len(all); n > 0 {
			if t, ok := textOf(all[n-1]); ok {
				return append(all[:n-1:n-1], VLit{t + s})
			}
		}
	}
	return append(all, v)
}

func putTogether(vs []Value) Value {
	out := vs[0]
	for _, v := range vs[1:] {
		out = prim(opaque+"join", out, v)
	}
	return out
}

func lettersIn(vs []Value) (n int) {
	for _, v := range vs {
		s, _ := textOf(v)
		n += len(s)
	}
	return n
}

// formatted is fmt.Sprintf(format, args...) for %s with strings and %d with ints, because that's how
// many controllers make names. It's nil for the rest.
func (c Ctx) formatted(format Value, args []argument) Value {
	f, ok := format.(VLit)
	text, ok2 := f.V.(string)
	if !ok || !ok2 {
		return nil
	}
	var out Value
	add := func(v Value) {
		if v == any(VLit{""}) {
			return
		}
		if out == nil {
			out = v
			return
		}
		out = prim(opaque+"join", out, v)
	}
	for text != "" {
		plain, rest, verb := strings.Cut(text, "%")
		if plain != "" {
			add(VLit{plain})
		}
		if !verb {
			break
		}
		if rest == "" || len(args) == 0 {
			return nil
		}
		var v, ty Value
		if err := try(func() {
			var t Term
			t, ty = c.infer(args[0].Expr)
			v = eval(c.Env, t)
		}); err != nil {
			return nil
		}
		switch t, _ := ty.(VPrim); {
		case rest[0] == 's' && t.Op == "string":
			add(v)
		case rest[0] == 'd' && isNum(ty):
			add(prim(opaque+"decimal", v))
		default:
			return nil
		}
		text, args = rest[1:], args[1:]
	}
	if len(args) > 0 {
		return nil
	}
	return out
}

// hasLetters finds a text that can't be empty.
func hasLetters(v Value) bool {
	switch x := v.(type) {
	case VLit:
		return x.V != any("")
	case VPrim:
		return x.Op == opaque+"decimal" || (x.Op == "+" || x.Op == opaque+"join") && (hasLetters(x.Args[0]) || hasLetters(x.Args[1]))
	}
	return false
}
