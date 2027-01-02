package main

// steady.go: what a loop leaves as it is.
//
//	for i := range list.Items {
//		list.Items[i].Done = true
//	}
//
// Memory that a loop may write to is unknown in each round, apart from what the invariants
// say. That means many of them, and all are dull: this field stays the same, and that slice
// keeps its length. So the checker tries that by itself. First it takes every field to stay
// the same. If a round turns out to change one, it starts again without that.

import "go/token"

// droppedAll is several of dropped at once.
type droppedAll []dropped

// leaf calls f for each field in memory of type ty, also those of structs in it. It makes a
// value from what that returns. names are the fields on the way.
func leaf(ty, val Value, name string, n *int, f func(n int, name string, ty, val Value) Value) Value {
	d, ok := ty.(VData)
	if !ok || !d.D.Struct || len(d.D.Guards) > 0 || len(d.D.Names) == 0 {
		*n++
		return f(*n, name, ty, val)
	}
	out := VCon{C: d.D.Cons[0], Params: d.Args}
	for i, field := range d.D.Names {
		out.Args = append(out.Args, leaf(eval(d.Args, d.D.Cons[0].Fields[i]), structField(d.D, d.Args, i, val), field, n, f))
	}
	return out
}

// lengthOf is what a slice keeps if only its elements change. For a map, that's whether it
// was made.
func lengthOf(ty, val Value) Value {
	if isMap(ty) {
		return prim("made", val)
	}
	return prim("len", val)
}

func (d *dropped) of(n int, whole bool) dropped {
	out := *d
	if out.i = -100 - 2*n; !whole {
		out.i--
	}
	return out
}

// steady is what m has in each round of a loop.
func (c Ctx) steady(s *For, m cell, drop map[dropped]bool) (Ctx, Value) {
	c = c.hidden("("+c.show(m.Ptr)+" in the loop)", m.Type)
	fresh := c.Env[c.level()-1]
	if guarded(m.Type) {
		return c, fresh
	}
	assigned := assignedFields(s)
	d := &dropped{loop: s, cell: m.ID}
	k := 0
	var olds []Value
	leaf(m.Type, m.Val, "", &k, func(_ int, _ string, _, val Value) Value {
		olds = append(olds, val)
		return val
	})
	k = 0
	val := leaf(m.Type, fresh, "", &k, func(n int, name string, ty, val Value) Value {
		if assigned[name] {
			drop[d.of(n, true)], drop[d.of(n, false)] = true, true
		}
		if !drop[d.of(n, true)] {
			return olds[n-1]
		}
		if lends(ty) && !drop[d.of(n, false)] {
			if isMap(ty) {
				c = c.assume(sameKey(vBool, prim("made", val), prim("made", olds[n-1])), true)
			} else {
				c = c.assume(prim("==", prim("len", val), prim("len", olds[n-1])), true)
			}
		}
		return val
	})
	c = c.meets(m.Type, val)
	return c, val
}

// meets learns what the structs in val require.
func (c Ctx) meets(ty, val Value) Ctx {
	d, ok := ty.(VData)
	if !ok || !d.D.Struct {
		return c
	}
	if con, ok := val.(VCon); ok {
		for i := range d.D.Names {
			c = c.meets(eval(d.Args, d.D.Cons[0].Fields[i]), con.Args[i])
		}
		for _, r := range d.D.requires(d.Args, con) {
			c = c.learnValue(r)
		}
	}
	return c
}

// stillSteady throws droppedAll if a round changed something that steady said stays.
func (c Ctx) stillSteady(s *For, top cell, now Value, drop map[dropped]bool) droppedAll {
	if guarded(top.Type) {
		return nil
	}
	d := &dropped{loop: s, cell: top.ID}
	var was []Value
	k := 0
	leaf(top.Type, top.Val, "", &k, func(_ int, _ string, _, val Value) Value {
		was = append(was, val)
		return val
	})
	var all droppedAll
	k = 0
	leaf(top.Type, now, "", &k, func(n int, _ string, ty, val Value) Value {
		same := func(a, b, ty Value) bool {
			return equal(c.level(), a, b) || c.proves(sameKey(ty, a, b))
		}
		if d := d.of(n, true); !drop[d] && !same(was[n-1], val, ty) {
			all = append(all, d)
		} else if d := d.of(n, false); lends(ty) && drop[d.of(n, true)] && !drop[d] {
			of := Value(vInt)
			if isMap(ty) {
				of = vBool
			}
			if !same(lengthOf(ty, was[n-1]), lengthOf(ty, val), of) {
				all = append(all, d)
			}
		}
		return val
	})
	return all
}

// assignedFields lists the fields that get another value in a loop, and "" if a pointer to
// something else than a struct is written through. It's a first guess, and stillSteady finds
// what is missing here. So what a variable of the loop itself points to is left out: most
// often that's new in each round.
func assignedFields(s *For) map[string]bool {
	out := map[string]bool{}
	inside := map[string]bool{}
	visit(s, func(n any) {
		switch s := n.(type) {
		case *Var:
			inside[s.Name.Name] = true
		case *Assign:
			for _, l := range s.Names {
				inside[l.Name] = inside[l.Name] || s.Define
			}
		}
	})
	visit(s, func(n any) {
		if s, ok := n.(*Store); ok && !inside[rootOf(s.Place)] {
			switch p := s.Place.(type) {
			case *Sel:
				out[p.Name] = true
			case *Deref:
				out[""] = true
			}
		}
	})
	return out
}

// rootOf is d for d.Spec.Replicas.
func rootOf(e Expr) string {
	for {
		switch x := e.(type) {
		case *Sel:
			e = x.X
		case *Deref:
			e = x.X
		case *Ident:
			return x.Name
		default:
			return ""
		}
	}
}

// ---- Counters

// A counter is a variable that the last part of for i := 0; i < n; i++ changes, and nothing
// else. It never goes below where it began, and not past n.
type counter struct {
	loop  *For
	id    int
	start Value
	down  bool
	end   Expr // n, or nil
}

// counters finds those of a loop.
func (c Ctx) counters(s *For, ids []int) (out []counter) {
	post, ok := s.Post.(*Assign)
	if !ok || post.Define || len(post.Names) != 1 || post.Box || len(post.Values) != 1 {
		return nil
	}
	step, ok := post.Values[0].(*Binary)
	k := c.lookup(post.Names[0].Name)
	if !ok || step.Op != token.ADD && step.Op != token.SUB || k < 0 || !isNum(c.Locals[k].Type) || !contains(ids, c.Locals[k].ID) {
		return nil
	}
	i := counter{loop: s, id: c.Locals[k].ID, start: c.Env[k], down: step.Op == token.SUB}
	if cond, ok := s.Cond.(*Binary); ok && cond.Op == token.LSS && !i.down {
		if x, ok := cond.L.(*Ident); ok && x.Name == post.Names[0].Name {
			i.end = cond.R
		}
	}
	return []counter{i}
}

// says gives what goes for it at the start of each round.
func (i counter) says(c Ctx) (all []Value) {
	x := c.Env[c.current(i.id)]
	if i.down {
		return []Value{prim("<=", x, i.start)}
	}
	all = []Value{prim("<=", i.start, x)}
	if i.end != nil {
		c.Spec = true
		try(func() {
			end := eval(c.Env, c.check(i.end, c.Locals[c.current(i.id)].Type))
			all = append(all, either(prim("<=", x, end), prim("==", x, i.start)))
		})
	}
	return all
}

func (i counter) dropped(n int) dropped { return dropped{loop: i.loop, cell: i.id, i: -10 - n} }

func (i counter) assume(c Ctx, drop map[dropped]bool) Ctx {
	for n, v := range i.says(c) {
		if !drop[i.dropped(n)] {
			c = c.assume(v, true)
		}
	}
	return c
}

func (i counter) changed(c Ctx, drop map[dropped]bool) (all droppedAll) {
	for n, v := range i.says(c) {
		if d := i.dropped(n); !drop[d] && !c.proves(v) {
			all = append(all, d)
		}
	}
	return all
}

// ---- Rows

// rows is about a slice of slices. If a loop only writes to elements of those, as in
// grid[y][x] = 1, then each of them keeps its length. It's taken for that first, as steady does.
func (c Ctx) rows(s *For, l Local, before Value, drop map[dropped]bool) Ctx {
	if !hasRows(l.Type) || !keepsLength(s, l.Name) || drop[dropped{loop: s, cell: l.ID, i: rowsKeep}] {
		return c
	}
	now := c.Env[c.level()-1]
	c.Env = append(Env(nil), c.Env...)
	c.Env[c.level()-1] = VPrim{Op: "build", Args: []Value{prim("len", before), VLam{"i", func(i Value) Value {
		return VPrim{Op: "build", Args: []Value{prim("len", prim("at", before, i)), VLam{"j", func(j Value) Value {
			return prim("at", prim("at", now, i), j)
		}}}}
	}}}}
	return c
}

// rowsKeep marks this in dropped.
const rowsKeep = -7

func hasRows(ty Value) bool { return isSlice(ty) && isSlice(ty.(VPrim).Args[0]) }

// rowsChanged reports whether rows was wrong about one of ids.
func (c Ctx) rowsChanged(s *For, ids []int, top Ctx, drop map[dropped]bool) (all droppedAll) {
	for _, id := range ids {
		l := top.Locals[top.current(id)]
		d := dropped{loop: s, cell: id, i: rowsKeep}
		if !hasRows(l.Type) || !keepsLength(s, l.Name) || drop[d] {
			continue
		}
		was, now := top.Env[top.current(id)], c.Env[c.current(id)]
		in := c.hidden("any index", vInt)
		k := in.Env[in.level()-1]
		in = in.assume(prim("<=", VLit{int64(0)}, k), true).assume(prim("<", k, prim("len", now)), true)
		if !in.proves(prim("==", prim("len", prim("at", now, k)), prim("len", prim("at", was, k)))) {
			all = append(all, d)
		}
	}
	return all
}
