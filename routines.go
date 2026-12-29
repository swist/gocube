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
	"fmt"
	"go/token"
	"maps"
	"slices"
)

// routine is a goroutine that somebody can wait for.
type routine struct {
	at    token.Pos
	group int // the number of its WaitGroup
	depth int // where that was declared
	from  Ctx // where it was started
	body  *Block
	cells []cell // what it took. Read: it only reads this
	uses  map[int]bool
	locks []gone // the mutexes of others that it locks

	drains  []gone        // the channels that it goes through until they are closed
	outer   []*routine    // goroutines that it may wait for itself
	settled map[int]Value // the counts of what it borrowed, once it's done
	empty   []Value       // the channels that are drained then
	run     *thread       // what it waits for
	common  int           // how many of the channels that run knows are still the same ones here
	leaves  string        // why there can't be many of these, if there is a reason

	// It's one of many, all started by the same line in a loop. These have used nothing
	// alone that others know of, so Wait learns nothing, except that they are done.
	many bool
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
	if id == nil || id.Name != "sync" || sel.Name != "WaitGroup" || c.lookup("sync") >= 0 && !s.ErrGroup {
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
	c.Sync = c.Sync || !s.ErrGroup
	v := c.target(s.Name, true)
	c.Cells++
	v.Type, v.ID, v.Group = groupType, c.level(), c.Cells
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
	v.Type, v.ID, v.New = ty, c.level(), lends(ty)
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
	group := c.Locals[i].Group
	if i < c.Literal {
		if sel.Name != "Wait" || c.WaitsFor == nil || i < c.Around {
			fail(id.At, "a goroutine can only Wait for the WaitGroup of the code around it. For anything else, give it one of its own")
		}
		c.WaitsFor[group] = true
		n := len(c.Started)
		c.Started = c.Started[:n:n]
		var rest []*routine
		for _, r := range c.Outside {
			if r.group == group {
				c.Started = append(c.Started, r)
			} else {
				rest = append(rest, r)
			}
		}
		c.Outside = rest
	} else if at, ok := c.Handed[group]; ok {
		fail(id.At, "the goroutine started%s waits for %s, so nobody else can use it any more", c.onLine(at), id.Name)
	}
	switch sel.Name {
	case "Go":
		if len(call.Args) != 1 {
			fail(sel.At, "Go needs one argument: %s.Go(func() { ... })", id.Name)
		}
		f, ok := call.Args[0].(*Routine)
		if !ok {
			fail(call.Args[0].Pos(), "write the goroutine here: %s.Go(func() { ... })", id.Name)
		}
		out, r := c.start(sel.At, f.Body, true, true, c.groupName(i))
		if !slices.ContainsFunc(c.Started, func(o *routine) bool { return o.many && o.at == r.at }) {
			r.group, r.depth = group, c.Locals[i].ID
			n := len(out.Started)
			out.Started = append(out.Started[:n:n], r)
		}
		return next(out.ran(r.at, VLit{true}))
	case "Wait":
		if len(call.Args) != 0 {
			fail(sel.At, "Wait takes no arguments")
		}
		c.waitsFor(sel.At, option{point: point{forGroup, c.groupName(i)}})
		return c.wait(sel.At, group, next)
	case "·full":
		c.waitsFor(sel.At, option{point: point{forGroup, c.groupName(i)}})
		return next(c)
	case "SetLimit":
		if len(call.Args) != 1 {
			fail(sel.At, "SetLimit needs one number")
		}
		if slices.ContainsFunc(c.Started, func(r *routine) bool { return r.group == group }) {
			fail(sel.At, "SetLimit panics if a goroutine of %s is still running, so it has to come before %s.Go", id.Name, id.Name)
		}
		n := eval(c.Env, c.check(call.Args[0], vInt))
		c.mustProve(call.Args[0].Pos(), "that this limit isn't 0. Then Go would wait for ever", negate(prim("==", n, VLit{int64(0)})))
		return next(c)
	case "Add", "Done":
		fail(sel.At, "%s only works if it's clear that the numbers agree: %s.Add(1) with go func() { defer %s.Done(); ... }() after it, or %s.Add(n) before a loop with n rounds that starts one in each. %s.Go(func() { ... }) does the counting for you", sel.Name, id.Name, id.Name, id.Name, id.Name)
	}
	fail(sel.At, "a WaitGroup has no %s here", sel.Name)
	return nil
}

func (c Ctx) groupName(i int) string { return fmt.Sprint(c.Locals[i].At) }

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
		out, _ := c.start(s.At, r.Body, true, false, "")
		return next(out.ran(s.At, VLit{true}))
	}
	if g, _, _ := c.callee(s.Call); g == nil {
		fail(s.Call.Pos(), "go needs a checked func, or a func() { ... }()")
	}
	for k, x := range s.Call.Args {
		if id, ok := x.(*Ident); ok && c.borrows(s.Call.Fn, k) == "owns" && c.lookup(id.Name) >= 0 && lends(c.Locals[c.lookup(id.Name)].Type) {
			fail(id.At, "a goroutine can't own a slice or a map yet, so it can't write to %s. Put it in a struct, and give it a pointer to that", id.Name)
		}
	}
	// The arguments are worked out right here, so they may use variables that change.
	out, _ := c.start(s.At, &Block{List: []Stmt{&Do{s.Call}}, End: s.At}, false, false, "")
	return next(out.ran(s.At, VLit{true}))
}

// start checks the body of a goroutine, and finds out what memory it uses. It
// returns what is left for the code that started it, and what the goroutine has.
func (c Ctx) start(at token.Pos, body *Block, literal, waited bool, group string) (Ctx, *routine) {
	uses, taken := map[int]bool{}, map[int]bool{}
	r := &routine{at: at, from: c, body: body, outer: c.Started}
	var locks []gone
	in := c.inner()
	in.Uses, in.Started, in.Outer, in.Locks, in.Drains = uses, nil, map[int]bool{}, &locks, &r.drains
	in.Outside, in.WaitsFor, in.InFunc = nil, nil, false
	r.run = &thread{}
	if c.logging() {
		r.run = c.begins("the goroutine started"+c.onLine(at), group, c.Thread.log)
		r.run.at, r.common = at, len(r.run.cands)
		in.Thread, in.Duties = r.run, nil
	}
	ends := c.newEndings()
	var left [][]cell // what it has at each of its ends
	if literal {
		in.Outside, in.WaitsFor, in.Around = c.Started, taken, c.Literal
	}
	for _, m := range c.Held {
		in.Outer[m.ID] = true
	}
	if literal {
		in.Literal = c.level()
		in.Assigned = maps.Clone(c.Assigned)
		in.note(body.List, nil)
	}
	in.routineBody(body, c.Held, func(c2 Ctx) Term {
		ends.add(c2)
		if !c2.proves(VLit{false}) {
			left = append(left, c2.Held)
		}
		c2.ended(body.End, nil)
		for _, m := range c2.Held {
			if _, used := uses[m.ID]; m.mustUnlock() && (used || !in.Outer[m.ID]) {
				if !waited {
					c2.stillLocked(body.End, m)
				}
				r.leaves = "it leaves " + c2.show(m.Ptr) + " locked"
			}
			// Wait notices this too, but not if there are many of these.
			for _, before := range c.Held {
				if m.ID == before.ID && len(m.Readers) > len(before.Readers) {
					r.leaves = "it leaves another goroutine running, which " + c2.borrower(m)
				}
			}
		}
		return done
	})
	surelyCancel(c.Held, left, uses)
	r.run.finish(uses)
	c.Begun = append(c.Begun[:len(c.Begun):len(c.Begun)], r)
	// Something that it made itself is nobody else's business.
	locks = slices.DeleteFunc(locks, func(l gone) bool {
		return !slices.ContainsFunc(c.Shared, func(s share) bool { return equal(c.level(), s.Ptr, l.ptr) }) && !c.among(c.Held, cell{Ptr: l.ptr, ID: -1})
	})
	for _, l := range locks {
		c.locks(l.ptr, l.at)
	}

	if len(taken) > 0 {
		r.leaves = "it waits for others"
		handed := maps.Clone(c.Handed)
		if handed == nil {
			handed = map[int]token.Pos{}
		}
		var others []*routine
		for _, o := range c.Started {
			if !taken[o.group] {
				others = append(others, o)
			}
		}
		for g := range taken {
			handed[g] = at
		}
		c.Started, c.Handed = others, handed
	}

	var rest, cells []cell
	for _, m := range c.Held {
		more, used := uses[m.ID]
		if !used {
			rest = append(rest, m)
			continue
		}
		if m.Volatile {
			fail(at, "possible race: a goroutine can't use %s, because %s", c.show(m.Ptr), whyVolatile)
		}
		c.used(m, more)
		if equal(c.level(), m.Type, funcLent) && !waited && group == "" {
			fail(at, "the caller only lent %s until this func returns, and nobody waits for a goroutine started with go. Use wg.Go and wg.Wait", c.show(m.Ptr))
		}
		mine := m
		mine.Readers = nil
		if more {
			c.Gone = append(c.Gone[:len(c.Gone):len(c.Gone)], gone{ptr: m.Ptr, at: at})
		} else {
			mine.Read = true
			if !m.Frozen && !slices.Contains(m.Readers, at) { // it's there if this is one of many
				m.Readers = append(m.Readers[:len(m.Readers):len(m.Readers)], at)
			}
			rest = append(rest, m)
		}
		cells = append(cells, mine)
	}
	c.Held = rest
	r.cells, r.locks, r.uses = cells, locks, uses
	return ends.settle(c, r), r
}

// routineBody runs a body that has no result, up to each place where it can end.
// held is what it started with.
func (c Ctx) routineBody(b *Block, held []cell, then func(Ctx) Term) Term {
	c.Want, c.Break, c.Continue, c.Labels, c.Rec, c.Deferred = noResult, nil, nil, nil, nil, nil
	end := func(c Ctx, at token.Pos) Term {
		return c.runDeferred(at, func(c Ctx) Term {
			c.settled(at, held)
			return then(c)
		})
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
		c.neverClosed(at, r)
		c.Held = append([]cell(nil), c.Held...)
		if r.many {
			for i, m := range c.Held {
				c.Held[i].Readers = without(m.Readers, r.at)
				c.Held[i].Back = m.Back || len(m.Readers) > len(c.Held[i].Readers)
			}
			if some := c.Ran[r.at]; some != nil {
				for _, ch := range r.empty {
					c = c.assume(either(negate(some), drained(ch)), true)
				}
			}
			return c.wait(at, group, next)
		}
		for i, m := range c.Held { // what it was reading
			for _, x := range r.cells {
				if x.ID == m.ID && x.Read {
					c.Held[i].Readers = without(m.Readers, r.at)
					c.Held[i].Back = true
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
		in.Held, in.Started, in.Uses, in.Outer, in.Locks, in.Drains = r.cells, nil, nil, nil, nil, nil
		in.Outside, in.WaitsFor, in.Around = r.outer, map[int]bool{}, r.from.Literal
		in.Thread = nil
		return in.routineBody(r.body, r.cells, func(c2 Ctx) Term {
			out := c2.unframe(c)
			out.Want, out.Return, out.Break, out.Continue, out.Labels, out.Rec, out.Scope = c.Want, c.Return, c.Break, c.Continue, c.Labels, c.Rec, c.Scope
			out.Again, out.Started, out.Uses = c.Again, c.Started, c.Uses
			out.Outer, out.Locks, out.Deferred = c.Outer, c.Locks, c.Deferred
			out.Outside, out.WaitsFor, out.Around, out.Handed, out.Drains, out.Shut = c.Outside, c.WaitsFor, c.Around, c.Handed, c.Drains, c.Shut
			out.Thread, out.Duties, out.Passed, out.Begun = c.Thread, c.Duties, c.Passed, c.Begun
			out.Held = c.Held
			for _, m := range c2.Held {
				if m.mustUnlock() && !c2.among(r.cells, m) {
					c2.stillLocked(r.body.End, m)
				}
				if !m.Read {
					out = out.hold(m)
				}
			}
			for _, m := range c2.Held {
				if v := r.settled[m.ID]; v != nil && m.Read {
					out = out.learnValue(prim("==", v, m.Val))
				}
			}
			return out.wait(at, group, next)
		})
	}
	return next(c.empty())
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
			c.race(at, m, "can't prove that nobody "+c.borrower(m)+" any more, and it was only borrowed")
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
	if isOpen(m.Type) {
		fail(at, "possible panic: %s\n    the goroutine started%s may still send on %s. Wait for it first", what, c.onLine(m.Readers[len(m.Readers)-1]), c.show(m.Ptr))
	}
	if isComing(m.Type) {
		fail(at, "%s\n    the goroutine started%s may still receive. Wait for it first", what, c.onLine(m.Readers[len(m.Readers)-1]))
	}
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
