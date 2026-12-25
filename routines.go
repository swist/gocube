package main

// routines.go: goroutines.
//
//	var wg sync.WaitGroup
//	wg.Go(func() { Deposit(mine, 5) })
//	wg.Go(func() { Deposit(yours, 7) })
//	wg.Wait()
//
// A goroutine takes the memory that it uses. Nobody has to write down which that
// is: the checker runs the body once, where it is started, and sees. What the
// body changes is gone until Wait. What it only reads can still be read, but not
// changed. So two goroutines, or a goroutine and the code that started it, never
// use the same memory while one of them changes it. That is what having no races
// means.
//
// Since nobody interferes, it makes no difference when the goroutine runs. So the
// checker runs it a second time at Wait, as if it had only now begun, and goes on
// with the result. It mustn't use any of that before: a goroutine may never finish.

import (
	"go/token"
	"maps"
	"slices"
)

// routine is a goroutine that somebody can wait for.
type routine struct {
	at    token.Pos
	group int // the ID of its WaitGroup
	from  Ctx // where it was started
	body  *Block
	cells []cell // what it took. Read: it only reads this
	locks []gone // the mutexes of others that it locks
}

var groupType = VPrim{Op: "sync.WaitGroup"}

func isGroup(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && p.Op == groupType.Op
}

// group handles var wg sync.WaitGroup.
func (c Ctx) group(s *Var, next func(Ctx) Term) Term {
	sel, ok := s.Type.(*Sel)
	var id *Ident
	if ok {
		id, _ = sel.X.(*Ident)
	}
	if id == nil || id.Name != "sync" || sel.Name != "WaitGroup" || c.lookup("sync") >= 0 {
		if id != nil && id.Name == "sync" && c.lookup("sync") >= 0 {
			fail(s.At, "sync is a variable here, so this isn't a sync.WaitGroup")
		}
		return c.zeroVar(s, next)
	}
	if !c.Owner {
		fail(s.At, "only a checked func can have a WaitGroup")
	}
	if s.Name.Name == "_" {
		fail(s.Name.At, "a WaitGroup needs a name")
	}
	c.Sync = true
	v := c.target(s.Name, true)
	v.Type, v.ID = groupType, c.level()
	return next(c.add(v, c.fresh(v.Name)))
}

// zeroVar handles var x T.
func (c Ctx) zeroVar(s *Var, next func(Ctx) Term) Term {
	t, _ := c.typ(s.Type)
	ty := eval(c.Env, t)
	z := c.zero(ty)
	if z == nil {
		fail(s.At, "%s has no zero value that is allowed or known here", c.show(ty))
	}
	v := c.target(s.Name, true)
	v.Type, v.ID, v.New = ty, c.level(), isSlice(ty)
	q := c.quote(z)
	return TLet{[]Term{q}, next(c.add(v, z))}
}

// groupCall handles wg.Go(func() { ... }) and wg.Wait(). For other calls it
// returns nil.
func (c Ctx) groupCall(e Expr, next func(Ctx) Term) Term {
	call, ok := e.(*Call)
	if !ok || call.Bracket {
		return nil
	}
	sel, ok := call.Fn.(*Sel)
	if !ok {
		return nil
	}
	id, ok := sel.X.(*Ident)
	if !ok {
		return nil
	}
	i := c.lookup(id.Name)
	if i < 0 || !isGroup(c.Locals[i].Type) {
		return nil
	}
	if i < c.Literal {
		fail(id.At, "a goroutine can't use the WaitGroup of the code around it yet, so give it one of its own")
	}
	group := c.Locals[i].ID
	switch sel.Name {
	case "Go":
		if len(call.Args) != 1 {
			fail(sel.At, "Go needs one argument: %s.Go(func() { ... })", id.Name)
		}
		f, ok := call.Args[0].(*Routine)
		if !ok {
			fail(call.Args[0].Pos(), "write the goroutine here: %s.Go(func() { ... })", id.Name)
		}
		out, cells, locks := c.start(sel.At, f.Body, true, true)
		n := len(c.Started)
		out.Started = append(c.Started[:n:n], &routine{sel.At, group, c, f.Body, cells, locks})
		return next(out)
	case "Wait":
		if len(call.Args) != 0 {
			fail(sel.At, "Wait takes no arguments")
		}
		return c.wait(sel.At, group, next)
	case "Add", "Done":
		fail(sel.At, "%s isn't supported. %s.Go(func() { ... }) does the counting for you", sel.Name, id.Name)
	}
	fail(sel.At, "a WaitGroup has no %s here", sel.Name)
	return nil
}

// goStmt handles go f(x) and go func() { ... }(). Nothing can wait for these, so
// what they take is gone for good.
func (c Ctx) goStmt(s *Go, next func(Ctx) Term) Term {
	if !c.Owner {
		fail(s.At, "only a checked func can start a goroutine")
	}
	visit(s.Call, func(n any) {
		if id, ok := n.(*Ident); ok {
			if i := c.lookup(id.Name); i >= 0 && c.Locals[i].Borrow != "" {
				fail(id.At, "%s is only borrowed until this func returns, and nobody waits for a goroutine started with go. Use wg.Go and wg.Wait", id.Name)
			}
		}
	})
	if r, ok := s.Call.Fn.(*Routine); ok {
		if len(s.Call.Args) > 0 {
			fail(s.Call.Args[0].Pos(), "this func takes no arguments")
		}
		out, _, _ := c.start(s.At, r.Body, true, false)
		return next(out)
	}
	if g, _, _ := c.callee(s.Call); g == nil {
		fail(s.Call.Pos(), "go needs a checked func, or a func() { ... }()")
	}
	for k, x := range s.Call.Args {
		if id, ok := x.(*Ident); ok && c.borrows(s.Call.Fn, k) == "owns" && c.lookup(id.Name) >= 0 && isSlice(c.Locals[c.lookup(id.Name)].Type) {
			fail(id.At, "a goroutine can't own a slice yet, so it can't write to %s. Put the slice in a struct, and give it a pointer to that", id.Name)
		}
	}
	// The arguments are worked out right here, so they may use variables that change.
	out, _, _ := c.start(s.At, &Block{List: []Stmt{&Do{s.Call}}, End: s.At}, false, false)
	return next(out)
}

// start checks the body of a goroutine, and finds out what memory it uses. It
// returns what is left for the code that started it, and what the goroutine has.
func (c Ctx) start(at token.Pos, body *Block, literal, waited bool) (Ctx, []cell, []gone) {
	uses := map[int]bool{}
	var locks []gone
	in := c.inner()
	in.Uses, in.Started, in.Outer, in.Locks = uses, nil, map[int]bool{}, &locks
	for _, m := range c.Held {
		in.Outer[m.ID] = true
	}
	if literal {
		in.Literal = c.level()
		in.Assigned = maps.Clone(c.Assigned)
		in.note(body.List, nil)
	}
	in.routineBody(body, c.Held, func(c2 Ctx) Term {
		for _, m := range c2.Held {
			if _, used := uses[m.ID]; m.mustUnlock() && (used || !in.Outer[m.ID]) && !waited {
				c2.stillLocked(body.End, m)
			}
		}
		return done
	})
	// Something that it made itself is nobody else's business.
	locks = slices.DeleteFunc(locks, func(l gone) bool {
		return !slices.ContainsFunc(c.Shared, func(s share) bool { return equal(c.level(), s.Ptr, l.ptr) }) && !c.among(c.Held, cell{Ptr: l.ptr, ID: -1})
	})
	for _, l := range locks {
		c.locks(l.ptr, l.at)
	}

	var rest, cells []cell
	for _, m := range c.Held {
		more, used := uses[m.ID]
		if !used {
			rest = append(rest, m)
			continue
		}
		c.used(m, more)
		mine := m
		mine.Readers = nil
		if more {
			c.Gone = append(c.Gone[:len(c.Gone):len(c.Gone)], gone{ptr: m.Ptr, at: at})
		} else {
			mine.Read = true
			m.Readers = append(m.Readers[:len(m.Readers):len(m.Readers)], at)
			rest = append(rest, m)
		}
		cells = append(cells, mine)
	}
	c.Held = rest
	return c, cells, locks
}

// routineBody runs a body that has no result, up to each place where it can end.
// held is what it started with.
func (c Ctx) routineBody(b *Block, held []cell, then func(Ctx) Term) Term {
	c.Want, c.Break, c.Continue, c.Rec, c.Deferred = noResult, nil, nil, nil, nil
	end := func(c Ctx, at token.Pos) Term {
		c = c.runDeferred(at)
		c.settled(at, held)
		return then(c)
	}
	c.Return = func(c Ctx, e Expr) Term {
		if e != nil {
			fail(e.Pos(), "a goroutine has no result, so it can't return one. Write it to memory instead")
		}
		return end(c, b.End)
	}
	return c.stmts(b.List, func(c Ctx) Term { return end(c, b.End) })
}

// wait runs the goroutines of a group, one after the other. Their order makes no
// difference. Then it goes on with next, holding what they give back.
func (c Ctx) wait(at token.Pos, group int, next func(Ctx) Term) Term {
	for i, r := range c.Started {
		if r.group != group {
			continue
		}
		c.Started = append(append([]*routine(nil), c.Started[:i]...), c.Started[i+1:]...)
		c.wouldBlock(at, r)
		c.Held = append([]cell(nil), c.Held...)
		for i, m := range c.Held { // what it was reading
			for _, x := range r.cells {
				if x.ID == m.ID && x.Read {
					c.Held[i].Readers = without(m.Readers, r.at)
				}
			}
		}
		in := c.frame(nil, nil)
		for i, l := range r.from.Locals {
			l.ID = in.level()
			hidden := l.Hidden
			in = in.add(l, r.from.Env[i])
			in.Locals[in.level()-1].Hidden = hidden
		}
		in = in.inner()
		in.Literal, in.Spec, in.Again = in.level(), false, true
		in.Held, in.Started, in.Uses, in.Outer, in.Locks = r.cells, nil, nil, nil, nil
		return in.routineBody(r.body, r.cells, func(c2 Ctx) Term {
			out := c2.unframe(c)
			out.Want, out.Return, out.Break, out.Continue, out.Rec, out.Scope = c.Want, c.Return, c.Break, c.Continue, c.Rec, c.Scope
			out.Again, out.Started, out.Uses = c.Again, c.Started, c.Uses
			out.Outer, out.Locks, out.Deferred = c.Outer, c.Locks, c.Deferred
			out.Held = c.Held
			for _, m := range c2.Held {
				if m.mustUnlock() && !c2.among(r.cells, m) {
					c2.stillLocked(r.body.End, m)
				}
				if !m.Read {
					out = out.hold(m)
				}
			}
			return out.wait(at, group, next)
		})
	}
	return next(c)
}

func without(readers []token.Pos, at token.Pos) (out []token.Pos) {
	for i, r := range readers {
		if r == at {
			return append(out, readers[i+1:]...)
		}
		out = append(out, r)
	}
	return out
}

// settled makes sure that nothing is left running that has to be waited for. held
// is what the func or goroutine started with, if it was running next to others.
func (c Ctx) settled(at token.Pos, held []cell) {
	if len(c.Started) > 0 {
		r := c.Started[0]
		fail(at, "the goroutine started%s may still be running here. Wait for it first, or start it with go if nobody needs it", c.onLine(r.at))
	}
	for _, m := range c.Held {
		if !m.Read {
			continue
		}
		before := 0
		for _, h := range held {
			if h.ID == m.ID {
				before = len(h.Readers)
			}
		}
		if len(m.Readers) > before {
			c.race(at, m, "can't prove that nobody reads "+c.show(m.Ptr)+" any more, and it was only borrowed")
		}
	}
}

// used notes that a goroutine uses memory. The code around it wants to know.
func (c Ctx) used(m cell, more bool) {
	if c.Uses != nil {
		c.Uses[m.ID] = c.Uses[m.ID] || more
	}
}

// race reports a change to memory that a goroutine reads.
func (c Ctx) race(at token.Pos, m cell, what string) {
	fail(at, "possible race: %s\n    the goroutine started%s may still be reading %s", what, c.onLine(m.Readers[len(m.Readers)-1]), c.show(m.Ptr))
}

func sameRoutines(a, b []*routine) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}
