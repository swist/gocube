package main

// counts.go: how many values go through a channel.
//
//	func Squares(nums []int) <-chan int
//		ensures owns(<-result) && coming(result) == len(nums)
//	{
//		out := make(chan int)
//		promise owed(out) == len(nums)
//		go func() {
//			defer close(out)
//			for i := range nums
//				invariant owed(out) == len(nums) - i
//			{
//				out <- nums[i] * nums[i]
//			}
//		}()
//		return out
//	}
//
// All of this is erased: in Go it's an ordinary channel, and nothing counts anything.
//
// A promise starts two counts at the same number, one for each end of the channel:
//
//	owed(ch)      how many values still have to be sent. A send takes one off, and
//	              close needs it to be 0
//	coming(ch)    how many are still to be received. A receive takes one off
//
// If a receive finds the channel closed, then all that was sent has been received. So then
// coming(ch) is 0, as long as nobody else receives too. That makes the receiving end
// something to own as well, but only for a channel with a promise:
//
//	owns(<-ch)      nobody else receives from it
//	receives(ch)    a loan: I may receive, and so may others
//	drained(ch)     it's closed, and nothing is left in it. This is a fact
//
// Goroutines that share an end each have a count of their own. The one who lent it takes
// off what a goroutine will have done as soon as it's started. That is fine, because the
// count is only worth something to who has all of the end again, after Wait.
//
// Not covered: which values these are, and whether they ever come.

import (
	"go/token"
	"slices"
	"strings"
)

// Promise is promise owed(ch) == n, right after ch was made.
type Promise struct {
	At token.Pos
	X  Expr
}

// uncounted is what the cell of a channel without a promise has in it.
var uncounted = VPrim{Op: "nothing"}

// comingFrom is the type of the cell of a receiving end.
func comingFrom(ch Value) Value { return prim("coming", ch.(VPrim).Args[0]) }

func isComing(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && p.Op == "coming"
}

// end stands for the receiving end of ch, where the cell of a pointer has the pointer.
func end(ch Value) Value { return prim("<-", ch) }

func drained(ch Value) Value { return prim("drained", ch) }

// isDrained reports whether nothing comes from ch any more. That is asked often, and most
// of the time nothing is known about it at all.
func (c Ctx) isDrained(ch Value) bool {
	var about func(v Value) bool
	about = func(v Value) bool {
		switch v := v.(type) {
		case VPrim:
			return v.Op == "drained"
		case VIf:
			return about(v.Cond) || about(v.Then) || about(v.Else)
		}
		return false
	}
	return slices.ContainsFunc(c.Facts, func(f Fact) bool {
		l, ok := f.V.(VLit)
		return ok && l.V != f.Is || about(f.V) // or nothing gets here, and then anything goes
	}) && c.proves(drained(ch))
}

// counts reports whether m has a count in it.
func (m cell) counts() bool {
	p, ok := m.Val.(VPrim)
	return isComing(m.Type) || isOpen(m.Type) && !(ok && p.Op == uncounted.Op)
}

// right writes down the right to use a cell, as a contract would.
func (c Ctx) right(ptr, ty Value, read bool) string {
	word := map[bool]string{false: "owns", true: "reads"}[read]
	if isOpen(ty) && read {
		word = "sends"
	} else if isComing(ty) && read {
		word = "receives"
		if p, ok := ptr.(VPrim); ok && p.Op == "<-" {
			ptr = p.Args[0]
		}
	}
	return word + "(" + c.show(ptr) + ")"
}

// borrower says what a goroutine that borrowed m may still do with it.
func (c Ctx) borrower(m cell) string {
	if isOpen(m.Type) {
		return "sends on " + c.show(m.Ptr)
	} else if isComing(m.Type) {
		return "receives from " + c.show(m.Ptr.(VPrim).Args[0])
	}
	return "reads " + c.show(m.Ptr)
}

// countName is what to call an unknown count in messages.
func (c Ctx) countName(m cell) string {
	if p, ok := m.Ptr.(VPrim); ok && isComing(m.Type) && p.Op == "<-" {
		return "coming(" + c.show(p.Args[0]) + ")"
	}
	return "owed(" + c.show(m.Ptr) + ")"
}

// ---- Syntax

// promise parses promise owed(ch) == n. A func or variable called promise still works.
func (p *parser) promise() Stmt {
	t := p.peek()
	if t.kind != token.IDENT || t.lit != "promise" || p.toks[p.i+1].kind != token.IDENT {
		return nil
	}
	p.next()
	x := p.expr()
	p.erase = append(p.erase, span{from: p.file.Offset(t.pos), to: p.lastEnd()})
	return &Promise{t.pos, x}
}

// saysOwed reports whether a contract has owed(x) in it, for the same x as in owns(x).
// Only then does it know that x has a promise to keep.
func saysOwed(es []Expr, x Expr) bool {
	id, ok := x.(*Ident)
	found := false
	for _, e := range es {
		visit(e, func(n any) {
			if call, is := n.(*Call); is && ok && len(call.Args) == 1 {
				f, _ := call.Fn.(*Ident)
				a, _ := call.Args[0].(*Ident)
				found = found || f != nil && a != nil && f.Name == "owed" && a.Name == id.Name
			}
		})
	}
	return found
}

// countsComing is saysOwed for coming(x).
func countsComing(es []Expr, name string) (found bool) {
	for _, e := range es {
		visit(e, func(n any) {
			if call, is := n.(*Call); is && len(call.Args) == 1 {
				found = found || isIdent(call.Fn, "coming") && isIdent(call.Args[0], name)
			}
		})
	}
	return found
}

func countsFor(es []Expr, name string) bool { return saysOwed(es, &Ident{Name: name}) }

// ---- Counting

// promises handles the statement. made is the channel that the one before it made.
func (c Ctx) promises(s *Promise, made Value) Ctx {
	const how = "write promise owed(ch) == n, with a number that is known here"
	b, ok := s.X.(*Binary)
	if !ok || b.Op != token.EQL {
		fail(s.At, how)
	}
	call, ok := b.L.(*Call)
	if !ok || call.Bracket || len(call.Args) != 1 {
		fail(s.At, how)
	}
	id, _ := call.Fn.(*Ident)
	x, _ := call.Args[0].(*Ident)
	if id == nil || x == nil || id.Name != "owed" || c.lookup("owed") >= 0 {
		fail(s.At, how)
	}
	spec := c
	spec.Spec = true
	t, ty := spec.infer(x)
	ch := eval(c.Env, t)
	if made == nil || !equal(c.level(), made, ch) {
		fail(s.At, "a promise about %s has to come right after the line that makes it, before anybody else can have it", x.Name)
	}
	n := eval(c.Env, spec.check(b.R, vInt))
	c.Held = slices.Clone(c.Held)
	c.Held[c.find(ch)].Val = n
	c.Duties = slices.DeleteFunc(slices.Clone(c.Duties), func(v Value) bool { return equal(c.level(), v, ch) })
	if c.logging() {
		log, name := c.Thread.log, c.nameOf(ch)
		log.promised[name] = true
		log.tight[name] = log.tight[name] || c.Room == nil || !c.proves(prim("<=", n, c.Room))
	}
	return c.hold(cell{Ptr: end(ch), Val: n, Type: comingFrom(ty)})
}

// counted reports whether ch has a promise and a receiving end that somebody owns, as far
// as this func can know.
func (c Ctx) counted(ch Value) bool {
	e := end(ch)
	return slices.ContainsFunc(c.ends(), func(o Value) bool { return equal(c.level(), o, e) })
}

// ends lists all receiving ends that this func has, or had.
func (c Ctx) ends() []Value {
	all := slices.Clone(c.Ends)
	for _, m := range c.Held {
		if isComing(m.Type) {
			all = append(all, m.Ptr)
		}
	}
	for _, g := range c.Gone {
		if p, ok := g.ptr.(VPrim); ok && p.Op == "<-" {
			all = append(all, g.ptr)
		}
	}
	return all
}

func receivable(ty Value) bool { return isChan(ty) && ty.(VPrim).Op != "chan<-" }

// named lets e be a channel with a promise, for a place that keeps an eye on who gets it.
// Everywhere else that is refused: somebody could receive from it, and then the count of
// whoever owns that end would be wrong.
func (c Ctx) named(e Expr) Expr {
	id, ok := e.(*Ident)
	if !ok || c.Spec || !c.Owner {
		return e
	}
	i := c.lookup(id.Name)
	if i < 0 || !receivable(c.Locals[i].Type) || !c.counted(c.Env[i]) {
		return e
	}
	c.Named = true
	c.infer(id)
	return &Known{id.At, c.Env[i], c.Locals[i].Type}
}

// leaks reports a channel with a promise that is about to go where nobody can follow it.
func (c Ctx) leaks(id *Ident, ch, ty Value) {
	if c.Named || c.Spec || !c.Owner && !c.Later || !receivable(ty) || !c.counted(ch) {
		return
	}
	fail(id.At, "%s has a promise about how many values come, so it has to be clear who receives them. It can be passed to a func, returned, or given another name, but not put away here", id.Name)
}

// count handles owed(ch), coming(ch) and drained(ch).
func (c Ctx) count(id *Ident, e *Call) (Term, Value) {
	if !c.Spec || !c.Owner {
		fail(id.At, "%s only makes sense in the contract of a checked func, an invariant, an assert or a promise", id.Name)
	}
	if len(e.Args) != 1 {
		fail(id.At, "%s needs one argument, as in %s(ch)", id.Name, id.Name)
	}
	t, ty := c.infer(e.Args[0])
	if !isChan(ty) {
		fail(e.Args[0].Pos(), "%s needs a channel, but this has type %s", id.Name, c.show(ty))
	}
	ch := eval(c.Env, t)
	name := c.show(ch)
	if id.Name == "drained" {
		return c.quote(drained(ch)), vBool
	}
	ptr, whole, loan := ch, "owns("+name+")", "sends("+name+")"
	if id.Name == "coming" {
		ptr, whole, loan = end(ch), "owns(<-"+name+")", "receives("+name+")"
	}
	i := c.find(ptr)
	if i < 0 {
		for _, g := range c.Gone {
			if equal(c.level(), g.ptr, ptr) && g.closed {
				fail(id.At, "%s was closed%s, so nothing is owed any more", name, c.onLine(g.at))
			} else if equal(c.level(), g.ptr, ptr) && g.who == "" {
				fail(id.At, "the goroutine started%s has %s now, so only that knows %s(%s)", c.onLine(g.at), whole, id.Name, name)
			}
		}
		fail(id.At, "%s(%s) is a count of whoever has %s or %s, and here nobody does", id.Name, name, whole, loan)
	}
	m := c.Held[i]
	c.isThere(id.At, m, "what "+id.Name+"("+name+") is")
	if !m.counts() {
		fail(id.At, "nobody said how many values %s owes. Write promise owed(%s) == n right after it's made, or owed(%s) in the requires if it's a parameter", name, name, name)
	}
	c.used(m, false)
	return c.quote(m.Val), vInt
}

// tidy adds up a sum, and splits it in what is added and what is taken away. Going around
// the end of an int makes no difference to that. If there is too much to add up, ok is false.
func (c Ctx) tidy(v Value) (plus, minus Value, ok bool) {
	l := &linear{level: c.level()}
	l.add(v, 1)
	for _, k := range append(l.times[:len(l.times):len(l.times)], l.constant) {
		if k > 1<<30 || k < -1<<30 {
			return nil, nil, false
		}
	}
	var sides [2]Value
	put := func(x Value, k int64) {
		side := &sides[0]
		if k < 0 {
			side, k = &sides[1], -k
		}
		if k != 1 {
			x = prim("*", VLit{k}, x)
		}
		if *side == nil {
			*side = x
		} else {
			*side = prim("+", *side, x)
		}
	}
	for i, x := range l.unknowns {
		if k := l.times[i]; k != 0 {
			put(x, k)
		}
	}
	if n := l.constant; n > 0 {
		put(VLit{n}, 1)
	} else if n < 0 {
		put(VLit{-n}, -1)
	}
	for i, s := range sides {
		if s == nil {
			sides[i] = VLit{int64(0)}
		}
	}
	return sides[0], sides[1], true
}

// less is a - b, as short as possible.
func (c Ctx) less(a, b Value) Value {
	v := prim("-", a, b)
	if plus, minus, ok := c.tidy(v); !ok {
		return v
	} else if equal(c.level(), minus, VLit{int64(0)}) {
		return plus
	} else {
		return prim("-", plus, minus)
	}
}

// sameSum says that a sum is 0.
func (c Ctx) sameSum(v Value) Value {
	if plus, minus, ok := c.tidy(v); ok {
		return prim("==", plus, minus)
	}
	return prim("==", v, VLit{int64(0)})
}

// minus takes one off the count at place i.
func (c Ctx) minus(i int) Ctx {
	if c.Held[i].counts() {
		c.Held = slices.Clone(c.Held)
		c.Held[i].Val = c.less(c.Held[i].Val, VLit{int64(1)})
	}
	return c
}

// recount forgets a count, because somebody else had the end for a while.
func (c Ctx) recount(i int, why string) Ctx {
	c = c.hidden("("+c.countName(c.Held[i])+why+")", vInt)
	c.Held = slices.Clone(c.Held)
	c.Held[i].Val = c.Env[c.level()-1]
	return c
}

// receivesFrom finds the receiving end of ch, if ch has a promise. If not, it gives -1.
func (c Ctx) receivesFrom(at token.Pos, ch Value) int {
	i := c.find(end(ch))
	if i >= 0 {
		c.isThere(at, c.Held[i], "that this func may receive from "+c.show(ch))
		c.used(c.Held[i], false)
		return i
	}
	for _, g := range c.Gone {
		if !equal(c.level(), g.ptr, end(ch)) {
			continue
		}
		if g.who == "" {
			fail(at, "the goroutine started%s has owns(<-%s), and counts what comes. If this received too, that count would be wrong", c.onLine(g.at), c.show(ch))
		}
		fail(at, "%s took owns(<-%s)%s, and its ensures doesn't give it back", g.who, c.show(ch), c.onLine(g.at))
	}
	if slices.ContainsFunc(c.Ends, func(o Value) bool { return equal(c.level(), o, end(ch)) }) {
		fail(at, "somebody else counts what comes from %s, so this may not receive. If it should, say so in the requires: receives(%s), or owns(<-%s)", c.show(ch), c.show(ch), c.show(ch))
	}
	return -1
}

// empty uses that nothing more comes from a channel that is drained, for each receiving
// end that this func has all of.
func (c Ctx) empty() Ctx {
	for i, m := range c.Held {
		if !isComing(m.Type) || m.Read || len(m.Readers) > 0 {
			continue
		}
		if c.Outer[m.ID] && !c.Uses[m.ID] && !m.Back { // the code around it may receive too
			continue
		}
		if equal(c.level(), m.Val, VLit{int64(0)}) || !c.isDrained(m.Ptr.(VPrim).Args[0]) {
			continue
		}
		c.used(m, true)
		c = c.learnValue(prim("==", m.Val, VLit{int64(0)}))
		c.Held[i].Val = VLit{int64(0)}
	}
	return c
}

// allSent makes sure that a channel may be closed, as far as its promise goes.
func (c Ctx) allSent(at token.Pos, m cell) {
	if !m.counts() {
		return
	}
	for _, o := range c.Held {
		if zero := prim("==", m.Val, VLit{int64(0)}); isComing(o.Type) && !equal(c.level(), o.Ptr, end(m.Ptr)) && c.proves(prim("==", m.Val, o.Val)) && !c.proves(zero) {
			in := c.show(o.Ptr.(VPrim).Args[0])
			fail(at, "can't prove that %s has got all that was promised before it's closed here\n    need  owed(%s) == 0\n    know  owed(%s) == coming(%s), but not that nothing more is coming\n    that takes at least one goroutine that surely starts, only ends when %s is closed, and is waited for here",
				c.show(m.Ptr), c.show(m.Ptr), c.show(m.Ptr), in, in)
		}
	}
	c.mustProve(at, "that "+c.show(m.Ptr)+" has got all that was promised before it's closed here, so that owed("+c.show(m.Ptr)+") == 0", prim("==", m.Val, VLit{int64(0)}))
}

// countHint says what is probably missing if something about a count can't be proved.
func countHint(goal string) string {
	if !strings.Contains(goal, "owed(") && !strings.Contains(goal, "coming(") {
		return ""
	}
	switch {
	case strings.Contains(goal, " in the loop)"):
		return "\n    a loop only remembers of a count what its invariants say, for example  invariant owed(ch) == n - i"
	case strings.Contains(goal, " after the goroutine"):
		return "\n    this goroutine doesn't surely do the same each time. If it sends one value for each that it receives, say so in its loop:  invariant owed(out) == coming(in)"
	case strings.Contains(goal, " after "):
		return "\n    all that is known after a call is what its ensures says, for example  ensures owed(ch) == old(owed(ch)) - 1"
	}
	return ""
}

// ---- Calls

// given finds the arguments that are channels with a promise, and lets them through.
func (c Ctx) given(args []argument) ([]argument, map[int]Value) {
	var which map[int]Value
	for i, a := range args {
		if a.term != nil {
			continue
		}
		if k, ok := c.named(a.Expr).(*Known); ok && k != a.Expr {
			if which == nil {
				which, args = map[int]Value{}, slices.Clone(args)
			}
			args[i].Expr, which[i] = k, k.V
		}
	}
	return args, which
}

// claimsEnd reports whether a contract says that the parameter called name is received from.
func claimsEnd(es []Expr, name string) bool {
	return slices.ContainsFunc(conjuncts(es), func(e Expr) bool {
		call, ok := e.(*Call)
		if !ok || call.Bracket || len(call.Args) != 1 {
			return false
		}
		f, _ := call.Fn.(*Ident)
		x := call.Args[0]
		r, end := x.(*Recv)
		if end {
			x = r.X
		}
		id, _ := x.(*Ident)
		return f != nil && id != nil && id.Name == name && (f.Name == "owns" && end || f.Name == "receives" && !end)
	})
}

// returned makes sure that nobody gets a channel with a promise without knowing it.
func (c Ctx) returned(at token.Pos, d *Decl, names []string, types, out []Value) {
	for i, v := range out {
		if receivable(types[i]) && c.counted(v) && !claimsEnd(d.Ensures, names[i]) {
			fail(at, "%s has a promise, and whoever gets it here wouldn't know. Say ensures owns(<-%s), and how many are coming(%s)", c.show(v), names[i], names[i])
		}
	}
}

// ---- Loops and goroutines

// uses reports whether a loop clearly changes the count in m. If it does so in another
// way, sameCounts finds out later.
func (c Ctx) uses(s *For, m cell) bool {
	ch, receives := m.Ptr, isComing(m.Type)
	if receives {
		ch = ch.(VPrim).Args[0]
	}
	is := func(e Expr) bool {
		switch e := e.(type) {
		case *Ident:
			i := c.lookup(e.Name)
			return i >= 0 && equal(c.level(), c.Env[i], ch)
		case *Known:
			return equal(c.level(), e.V, ch)
		}
		return false
	}
	found := false
	last := map[*Recv]bool{} // there is no next round after these
	visit(s, func(n any) {
		switch n := n.(type) {
		case *Select:
			for _, k := range n.Cases {
				if l := k.Body.List; k.Do != nil && len(l) > 0 {
					if _, ends := l[len(l)-1].(*Return); ends {
						if _, sends := k.Do.(*Send); !sends {
							last[received(k.Do)] = true
						}
					}
				}
			}
		case *Recv:
			found = found || receives && !last[n] && is(n.X)
		case *Range:
			found = found || receives && is(n.Over)
		case *Send:
			found = found || !receives && is(n.Ch)
		}
	})
	return found
}

// sameCounts makes sure that a round which began with base only changes the counts that
// the loop has forgotten. If not, it starts again.
func (c Ctx) sameCounts(s *For, base []cell, forgot map[int]bool) {
	for _, m := range base {
		if !m.counts() || forgot[m.ID] {
			continue
		}
		if i := c.find(m.Ptr); i >= 0 && !c.proves(prim("==", c.Held[i].Val, m.Val)) {
			panic(dropped{loop: s, cell: m.ID, i: -1})
		}
	}
}

// sameChannel makes sure that a loop doesn't lose track of a channel with a promise: if a
// variable changes, only its type is known in the next round.
func (c Ctx) sameChannel(s *For, ids []int) {
	for _, id := range ids {
		k := c.current(id)
		if l := c.Locals[k]; receivable(l.Type) && c.counted(c.Env[k]) {
			fail(s.At, "this loop changes %s, which has a promise about how many values come. Use a new variable in each round", l.Name)
		}
	}
}

// endings collects what is the same whenever a goroutine ends, for the counts of what it
// borrowed. from is where it started.
type endings struct {
	from  Ctx
	cells []cell // those with a count
	seen  bool
	last  map[int]Value   // the count at the end, by ID, if it can be told outside
	alike map[[2]int]bool // whether two counts have gone down by the same
	empty map[int]bool    // which channels are drained
}

func (c Ctx) newEndings() *endings {
	e := &endings{from: c}
	for _, m := range c.Held {
		if m.counts() {
			e.cells = append(e.cells, m)
		}
	}
	return e
}

func (e *endings) add(c Ctx) {
	if len(e.cells) == 0 {
		return
	}
	now := map[int]Value{}
	for _, m := range c.Held {
		now[m.ID] = m.Val
	}
	same := func(a, b Value) bool {
		return equal(c.level(), a, b) || c.proves(c.sameSum(prim("-", a, b)))
	}
	if !e.seen {
		e.seen = true
		e.last, e.alike, e.empty = map[int]Value{}, map[[2]int]bool{}, map[int]bool{}
		for i, m := range e.cells {
			v := now[m.ID]
			if v == nil {
				continue
			}
			for _, try := range []Value{v, m.Val, VLit{int64(0)}} {
				if e.from.knows(try) && same(try, v) {
					e.last[m.ID] = try
					break
				}
			}
			for _, o := range e.cells[:i] {
				e.alike[[2]int{o.ID, m.ID}] = true
			}
			e.empty[m.ID] = isComing(m.Type)
		}
	}
	for i, m := range e.cells {
		v := now[m.ID]
		if l := e.last[m.ID]; l != nil && (v == nil || !same(l, v)) {
			delete(e.last, m.ID)
		}
		for _, o := range e.cells[:i] {
			k, w := [2]int{o.ID, m.ID}, now[o.ID]
			changed := func(m cell, v Value) bool { return v != nil && !equal(c.level(), m.Val, v) }
			e.alike[k] = e.alike[k] && isOpen(o.Type) != isOpen(m.Type) && changed(o, w) && changed(m, v) && c.proves(c.sameSum(prim("-", prim("-", o.Val, w), prim("-", m.Val, v))))
		}
		e.empty[m.ID] = e.empty[m.ID] && c.isDrained(m.Ptr.(VPrim).Args[0])
	}
}

// settle takes off what a new goroutine will have done with the ends that it borrows. If
// that can't be told, the count is unknown, but it may still be known that two go down by
// the same.
func (e *endings) settle(c Ctx, r *routine) Ctx {
	r.settled = map[int]Value{}
	for k, m := range e.cells {
		i := slices.IndexFunc(c.Held, func(h cell) bool { return h.ID == m.ID })
		if _, used := r.uses[m.ID]; i < 0 || !used {
			continue
		}
		v := e.last[m.ID]
		for _, o := range e.cells[:k] {
			if v == nil && r.settled[o.ID] != nil && e.alike[[2]int{o.ID, m.ID}] {
				v = c.less(m.Val, prim("-", o.Val, r.settled[o.ID]))
			}
		}
		if v == nil {
			c = c.recount(i, " after the goroutine"+c.onLine(r.at))
			v = c.Held[i].Val
		}
		c.Held = slices.Clone(c.Held)
		c.Held[i].Val = v
		r.settled[m.ID] = v
		if e.empty[m.ID] {
			r.empty = append(r.empty, m.Ptr.(VPrim).Args[0])
		}
	}
	return c
}

// ran says that a goroutine was started here.
func (c Ctx) ran(at token.Pos, is Value) Ctx {
	old := c.Ran
	c.Ran = map[token.Pos]Value{at: is}
	for k, v := range old {
		if k != at {
			c.Ran[k] = v
		}
	}
	return c
}

// didRun says that a goroutine from this loop has been started at least once, unless the
// variables are still what they were before the first round. c is there, and top in any
// round. drop has the goroutines that not every round starts.
func (top Ctx) didRun(s *For, c Ctx, ids []int, drop map[dropped]bool) Ctx {
	var first Value
	for _, id := range ids {
		if k := c.current(id); equal(c.level(), c.Locals[k].Type, vInt) {
			same := prim("==", top.Env[top.current(id)], c.Env[k])
			if first == nil {
				first = same
			} else {
				first = choose(first, func() Value { return same }, func() Value { return VLit{false} })
			}
		}
	}
	for _, r := range c.Started {
		if !r.many || r.at < s.At || r.at > s.Body.End || !r.matters() {
			continue
		}
		top = top.hidden("a goroutine"+top.onLine(r.at)+" was started", vBool)
		b := top.Env[top.level()-1]
		top = top.ran(r.at, b)
		if first != nil && !drop[dropped{loop: s, cell: -1, i: int(r.at)}] {
			top = top.assume(either(first, b), true)
		}
	}
	return top
}

// stillRan makes sure that a round has started what didRun says.
func (c Ctx) stillRan(s *For, drop map[dropped]bool) {
	for _, r := range c.Started {
		if !r.many || r.at < s.At || r.at > s.Body.End || !r.matters() {
			continue
		}
		if d := (dropped{loop: s, cell: -1, i: int(r.at)}); !drop[d] && (c.Ran[r.at] == nil || !c.proves(c.Ran[r.at])) {
			panic(d)
		}
	}
}

// matters reports whether anybody wants to know if r was started.
func (r *routine) matters() bool {
	if len(r.empty) > 0 {
		return true
	}
	for i := range r.run.cands {
		if r.run.mayDrain(i) {
			return true
		}
	}
	return false
}
