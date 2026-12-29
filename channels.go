package main

// channels.go: channels.
//
//	func Squares(nums []int) <-chan int {
//		out := make(chan int)
//		go func() {
//			defer close(out)
//			for _, n := range nums {
//				out <- n * n
//			}
//		}()
//		return out
//	}
//
// Two different things go on here, and each has its own rule.
//
// What a value brings along. A send takes it from the sender, and a receive gives it
// to the receiver. It depends only on the type of the elements:
//
//	chan *T             owns(p), so all that T requires of memory too
//	chan *T, a mutex    shared(p)
//	chan T, a struct    what the requires of T says about memory
//	anything else       nothing: it's just a value
//
// Whether the channel is still open. Sending on a closed channel crashes, and so does
// closing it again. So these need a right, which works like the right to memory:
//
//	owns(ch)     nobody else can close it. I may send, and close it, once
//	sends(ch)    a loan: it stays open until I'm done. I may only send
//
// A loan can be given to any number of goroutines. So a WaitGroup also knows when all
// of them are done sending, and ch can be closed. Receiving needs no right at all.
//
// In the list of what is held, a channel is a cell like any other, with nothing in it.
//
// Not covered: which values arrive, in which order, and whether anybody is there to
// receive them. The last one is in hangs.go.

import (
	"fmt"
	"go/token"
	"slices"
)

type (
	ChanType struct { // chan T, <-chan T or chan<- T
		At   token.Pos
		Op   string
		Elem Expr
	}
	Recv struct { // <-X
		At token.Pos
		X  Expr
		// In a range. It only ends when the channel is closed, or if something in its body
		// leaves the loop.
		Range, Leaves bool
		Chosen        bool // in a select, which does the waiting
	}
	EmptyStruct struct { // struct{}, or its value struct{}{}
		At    token.Pos
		Value bool
	}
	Send struct { // Ch <- X
		At     token.Pos
		Ch, X  Expr
		Chosen bool // in a select, which does the waiting
	}
	Select struct {
		At    token.Pos
		Cases []Comm
	}
	Comm struct { // Do is nil for default
		At   token.Pos
		Do   Stmt
		Body *Block
	}
)

func (e *ChanType) Pos() token.Pos    { return e.At }
func (e *Recv) Pos() token.Pos        { return e.At }
func (e *EmptyStruct) Pos() token.Pos { return e.At }

var emptyStruct = VPrim{Op: "struct{}"}

func isChan(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && (p.Op == "chan" || p.Op == "<-chan" || p.Op == "chan<-")
}

// openChan is the type of the cell of a channel.
func openChan(ty Value) Value { return prim("open", ty.(VPrim).Args[0]) }

func isOpen(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && p.Op == "open"
}

// ---- Syntax

// chanType parses the rest of a channel type, of which t is the first token.
func (p *parser) chanType(t tok) Expr {
	op := "chan"
	if t.kind == token.ARROW {
		p.want(token.CHAN)
		op = "<-chan"
	} else if p.got(token.ARROW) {
		op = "chan<-"
	}
	return &ChanType{t.pos, op, p.elemType()}
}

func (p *parser) selectStmt() Stmt {
	defer p.inside(false)()
	s := &Select{At: p.next().pos}
	p.want(token.LBRACE)
	for p.peek().kind != token.RBRACE {
		k := Comm{At: p.peek().pos, Body: &Block{}}
		if !p.got(token.DEFAULT) {
			p.want(token.CASE)
			at := p.peek().pos
			k.Do = p.stmt()
			if !communicates(k.Do) {
				fail(at, "a case of a select has to be a send or a receive")
			}
		}
		p.want(token.COLON)
		for t := p.peek().kind; t != token.CASE && t != token.DEFAULT && t != token.RBRACE; t = p.peek().kind {
			k.Body.List = append(k.Body.List, p.stmt())
			if !p.got(token.SEMICOLON) {
				break
			}
		}
		k.Body.End = p.peek().pos
		s.Cases = append(s.Cases, k)
	}
	p.next()
	return s
}

func communicates(s Stmt) bool {
	recv := func(e Expr) bool { _, ok := e.(*Recv); return ok }
	switch s := s.(type) {
	case *Send:
		return true
	case *Do:
		return recv(s.Call)
	case *Assign:
		return len(s.Values) == 1 && recv(s.Values[0])
	case *Store:
		return recv(s.Value)
	}
	return false
}

// ---- Making one

func (c Ctx) chanType(e *ChanType) (Term, Value) {
	t, l := c.typ(e.Elem)
	if l > 0 || !smallType(eval(c.Env, t)) {
		fail(e.Elem.Pos(), "a channel can only carry an ordinary type")
	}
	return TPrim{Op: e.Op, Args: []Term{t}}, VUniv{Level: 0}
}

// makesChan recognises make(chan T), and gives its type.
func (c Ctx) makesChan(e Expr) (*Call, Value) {
	call := c.builtinCall(e, "make")
	if call == nil || len(call.Args) == 0 {
		return nil, nil
	}
	var ty Value
	if try(func() { t, _ := c.typ(call.Args[0]); ty = eval(c.Env, t) }) != nil || !isChan(ty) {
		return nil, nil
	}
	return call, ty
}

// makeChan handles make(chan T) and make(chan T, room). Whoever makes it owns it.
func (c Ctx) makeChan(e *Call, ty Value, then func(Ctx, Term, Value) Term) Term {
	if !c.Owner {
		fail(e.Pos(), "only a checked func can make a channel")
	}
	if len(e.Args) > 2 {
		fail(e.Pos(), "write make(chan T) or make(chan T, capacity)")
	}
	c.Room = nil
	if len(e.Args) == 2 {
		room := eval(c.Env, c.index(e.Args[1]))
		c.mustProve(e.Args[1].Pos(), "that this capacity isn't negative", prim("<=", VLit{int64(0)}, room))
		c.Room = room
	}
	out := c.hidden("a new channel", ty)
	ch, open := out.Env[c.level()], openChan(ty)
	out = out.unlikeHeld(ch, ty, open)
	out = out.hold(cell{Ptr: ch, Val: uncounted, Type: open})
	if room := c.Room; room == nil {
		out = out.assume(prim("==", prim(opaque+"cap", ch), VLit{int64(0)}), true)
	} else {
		out = out.assume(prim("==", prim(opaque+"cap", ch), room), true)
	}
	out.Made = ch
	name := fmt.Sprint("@", e.Pos())
	out = out.nameChan(ch, name)
	out.Duties = append(out.Duties[:len(out.Duties):len(out.Duties)], ch)
	if out.logging() {
		out.Thread.log.made = append(out.Thread.log.made, name)
	}
	return then(out, out.quote(ch), ty)
}

// ---- What comes with a value

// carries says what a value of type ty brings along, as a contract about value.
func (c Ctx) carries(at token.Pos, ty Value) []Expr {
	about := func(word string) []Expr {
		return []Expr{&Call{Fn: &Ident{At: at, Name: word}, Args: []Expr{&Ident{At: at, Name: "result"}}}}
	}
	switch t := ty.(type) {
	case VPrim:
		if t.Op == "*" && hasMutex(t.Args[0]) {
			return about("shared")
		} else if t.Op == "*" {
			return about("owns")
		}
		return nil
	case VData:
		return t.D.Guards
	case VPi:
		return nil
	}
	// If this turns out to be a pointer, somebody has to hand it over, and here nobody would.
	fail(at, "%s could be a pointer, and then whoever receives it owns what it points to. So a func that works for any type can't use a channel of it yet", c.show(ty))
	return nil
}

// inValue is a frame to look at the contract that carries gives, for the value v.
func (c Ctx) inValue(ty, v Value) Ctx {
	if d, ok := ty.(VData); ok {
		return c.fieldsOf(d, v)
	}
	return c.frame([]Local{{Name: "result", Type: ty}}, []Value{v})
}

// handOver takes what comes with v from the sender.
func (c Ctx) handOver(at token.Pos, v, ty Value, by string) Ctx {
	es := c.carries(at, ty)
	if len(es) == 0 {
		return c
	}
	if p, ok := ty.(VPrim); ok && hasMutex(p.Args[0]) {
		if _, ok := c.isShared(v); !ok && c.find(v) < 0 {
			fail(at, "can't prove what this send hands over: shared(%s)", c.show(v))
		}
		return c
	}
	before := len(c.Gone)
	f := c.inValue(ty, v)
	f.Via = by
	f = f.take(es, at, "what this send hands over", "", nil)
	f.Gone = slices.Clone(f.Gone)
	for i := before; i < len(f.Gone); i++ {
		f.Gone[i].sent = true
	}
	return f.unframe(c)
}

// ---- Sending and closing

// channel works out a channel, for a send or a close.
func (c Ctx) channel(e Expr, what string) (ch, ty Value) {
	if !c.Owner {
		fail(e.Pos(), "only a checked func can %s a channel", what)
	}
	t, ty := c.infer(c.named(e))
	if !isChan(ty) {
		fail(e.Pos(), "can't %s this, because it has type %s", what, c.show(ty))
	}
	if ty.(VPrim).Op == "<-chan" {
		fail(e.Pos(), "can't %s a %s, which is only for receiving", what, c.show(ty))
	}
	return eval(c.Env, t), ty
}

// stillOpen finds the right to use ch, at least on loan.
func (c Ctx) stillOpen(at token.Pos, ch, ty Value) int {
	what := "that " + c.show(ch) + " is still open here"
	i := c.find(ch)
	if i < 0 {
		c.whichOne(ch, openChan(ty), try(func() { c.noRight(at, ch, what) }))
	}
	c.isThere(at, c.Held[i], what)
	return i
}

// noEnd reports that somebody else may receive from a channel. ptr is its receiving end.
func (c Ctx) noEnd(at token.Pos, ptr Value, what string) {
	ch := ptr.(VPrim).Args[0]
	c.receivesFrom(at, ch)
	fail(at, "can't prove %s\n    nobody counts what comes from %s. If it was made here, write promise owed(%s) == n right after that. If not, say so in the requires: owns(<-%s)", what, c.show(ch), c.show(ch), c.show(ch))
}

// noRight reports that nothing says ch is open.
func (c Ctx) noRight(at token.Pos, ch Value, what string) {
	name := c.show(ch)
	if p, ok := ch.(VPrim); ok && p.Op == "nil" {
		fail(at, "can't prove %s: it's nil, and nothing ever goes through a nil channel", what)
	}
	for i := len(c.Gone) - 1; i >= 0; i-- {
		g := c.Gone[i]
		if !equal(c.level(), g.ptr, ch) && !c.proves(prim("same", g.ptr, ch)) {
			continue
		}
		switch {
		case g.closed:
			fail(at, "possible panic: can't prove %s\n    it was closed%s", what, c.onLine(g.at))
		case g.sent:
			fail(at, "possible panic: can't prove %s\n    the send%s gave away the right to close it", what, c.onLine(g.at))
		case g.who == "":
			fail(at, "possible panic: can't prove %s\n    the goroutine started%s may close it at any time", what, c.onLine(g.at))
		}
		fail(at, "possible panic: can't prove %s\n    %s took owns(%s)%s, and its ensures doesn't give it back, so it may have closed it", what, g.who, name, c.onLine(g.at))
	}
	fail(at, "possible panic: can't prove %s\n    nothing here says so. If the caller knows, say it: requires sends(%s), or owns(%s) to close it too", what, name, name)
}

func (c Ctx) send(s *Send, next func(Ctx) Term) Term {
	return c.hoist(s.Ch, false, func(c Ctx, on Expr) Term {
		return c.hoist(s.X, true, func(c Ctx, x Expr) Term {
			ch, ty := c.channel(on, "send on")
			elem := ty.(VPrim).Args[0]
			return c.effect(x, elem, func(c Ctx, t Term, _ Value) Term {
				i := c.stillOpen(on.Pos(), ch, ty)
				c.used(c.Held[i], false)
				if !s.Chosen {
					c.waitsFor(s.At, c.sending(ch))
				}
				c = c.minus(i)
				return next(c.handOver(x.Pos(), eval(c.Env, t), elem, c.nameOf(ch)))
			})
		})
	})
}

// closeCall handles close(ch).
func (c Ctx) closeCall(e *Call, next func(Ctx) Term) Term {
	if len(e.Args) != 1 {
		fail(e.Pos(), "close needs one channel")
	}
	return c.hoist(e.Args[0], false, func(c Ctx, x Expr) Term {
		ch, ty := c.channel(x, "close")
		return next(c.closes(e.Pos(), ch, ty))
	})
}

func (c Ctx) closes(at token.Pos, ch, ty Value) Ctx {
	i := c.stillOpen(at, ch, ty)
	m := c.Held[i]
	if m.Read {
		fail(at, "possible panic: this func may only send on %s, because others may still do so too. To close it, it needs owns(%s) in its requires", c.show(ch), c.show(ch))
	}
	if len(m.Readers) > 0 {
		c.race(at, m, "can't close "+c.show(ch)+" here")
	}
	c.allSent(at, m)
	c.used(m, true)
	c.Held = append(append([]cell(nil), c.Held[:i]...), c.Held[i+1:]...)
	c.Gone = append(c.Gone[:len(c.Gone):len(c.Gone)], gone{ptr: ch, at: at, closed: true})
	return c
}

// ---- Receiving

// noValue is the type of a variable that has a value its real type doesn't allow. It
// can't be used.
var noValue = VPrim{Op: "the zero value of a closed channel"}

// receive handles <-ch. If the channel may be closed, there are two cases: a value that
// somebody sent, with what comes along, or the zero value. then gets both, one after the
// other, with ok set to true or false.
func (c Ctx) receive(e *Recv, comma bool, then func(c Ctx, v, ty, ok Value) Term) Term {
	if c.Spec || !c.Owner {
		fail(e.At, "only a checked func can receive, and only in its body")
	}
	t, ty := c.infer(c.named(e.X))
	if !isChan(ty) {
		fail(e.X.Pos(), "can't receive from this, because it has type %s", c.show(ty))
	}
	if ty.(VPrim).Op == "chan<-" {
		fail(e.X.Pos(), "can't receive from a %s, which is only for sending", c.show(ty))
	}
	ch, elem := eval(c.Env, t), ty.(VPrim).Args[0]
	es := c.carries(e.At, elem)
	if p, ok := ch.(VPrim); ok && p.Op == "nil" {
		if !e.Chosen {
			c.waitsFor(e.At)
		}
		return done // it waits for ever, so nothing after this runs
	}

	// Whoever has a right to the channel knows that it's open.
	open := false
	if i := c.find(ch); i >= 0 && (c.Held[i].Unless == nil || c.proves(negate(c.Held[i].Unless))) {
		_, used := c.Uses[c.Held[i].ID]
		open = !c.Outer[c.Held[i].ID] || used
		if open && e.Range && !e.Leaves && !c.Again {
			fail(e.X.Pos(), "this loop never ends, because %s is never closed: only this func can do that, or whoever lent it, and they wait for this func", c.show(ch))
		}
	}
	if e.Range && !e.Leaves && c.Drains != nil {
		*c.Drains = append(*c.Drains, gone{ptr: ch, at: e.At})
	}

	if !e.Chosen {
		o := c.receiving(ch)
		if e.Range {
			o.kind = forShut
		}
		c.waitsFor(e.At, o)
	}
	count := c.receivesFrom(e.X.Pos(), ch) // before the zero value, because that doesn't count
	sent := c.hidden("the value from "+c.show(ch), elem)
	v := sent.Env[c.level()]
	if count >= 0 {
		sent = sent.minus(count)
	}
	if len(es) > 0 {
		f := sent.inValue(elem, v)
		sent = f.give(es, "it was received").unframe(sent)
	}
	zero := c.zero(elem)
	if open || !(!comma && len(es) == 0 && zero != nil && count < 0) {
		sent = sent.goesOn(ch) // it was a real value
	} else if _, ok := zero.(VLit); ok { // or it's what a closed channel gives
		sent = sent.assume(either(sameKey(elem, v, zero), negate(ended(ch, c.Moment))), true)
	}
	if open || !comma && len(es) == 0 && zero != nil && count < 0 {
		return then(sent, v, elem, VLit{true}) // a zero is a value like any other
	}
	sent.Twice = true
	then(sent, v, elem, VLit{true})
	shut := c
	shut.Twice = true
	if count >= 0 {
		shut = shut.assume(drained(ch), true).empty()
		if !comma && shut.proves(VLit{false}) {
			return done // more must be coming, so it isn't closed
		}
	} else {
		shut = shut.assume(drained(ch), true)
	}
	shut.Shut = append(c.Shut[:len(c.Shut):len(c.Shut)], e.At)
	if zero == nil {
		zero, elem = uncounted, noValue
	}
	then(shut, zero, elem, VLit{false})
	return done
}

// fromShut explains a nil that a closed channel gave.
func (c Ctx) fromShut() string {
	if len(c.Shut) == 0 {
		return ""
	}
	hint := "\n    the receive" + c.onLine(c.Shut[len(c.Shut)-1]) + " gives nil if the channel is closed. To rule that out, use v, ok := <-ch and look at ok"
	for _, m := range c.Held {
		if isComing(m.Type) {
			return hint + ". Or prove that more are coming, for example with  invariant " + c.countName(m) + " == n - i"
		}
	}
	return hint
}

// receiveOne is receive for a place that needs one value.
func (c Ctx) receiveOne(e *Recv, then func(Ctx, Term, Value) Term) Term {
	return c.receive(e, false, func(c Ctx, v, ty, _ Value) Term {
		if equal(c.level(), ty, noValue) {
			fail(e.At, "if the channel is closed, this gives a zero value, which its type doesn't allow. Use v, ok := <-ch, or range")
		}
		return then(c, c.quote(v), ty)
	})
}

// rangeChan handles for v := range ch, as if it were
//
//	for { v, ok := <-ch; if !ok { break }; ... }
func (c Ctx) rangeChan(s *Range, over Value, ty Value, next func(Ctx) Term) Term {
	at := s.Loop.At
	if s.Value != nil {
		fail(s.Value.At, "ranging over a channel gives only one value")
	}
	name := func(n string) *Ident { return &Ident{At: at, Name: n} }
	v := s.Key
	if v == nil {
		v = name("_")
	}
	recv := &Recv{At: s.Over.Pos(), X: &Known{s.Over.Pos(), over, ty}, Range: true, Leaves: leaves(s.Loop.Body.List)}
	loop := *s.Loop
	loop.Cond = name("true")
	body := *loop.Body
	body.List = []Stmt{
		&Assign{At: at, Define: true, Names: []*Ident{v, name("·ok")}, Values: []Expr{recv}},
		&If{At: at, Cond: &Not{at, name("·ok")}, Then: &Block{List: []Stmt{&Jump{At: at, Go: token.BREAK}}, End: at}},
		loop.Body,
	}
	loop.Body = &body
	return c.stmts([]Stmt{&loop}, next)
}

// leaves reports whether statements may end the loop around them early.
func leaves(list []Stmt) bool {
	found := false
	var walk func(n any, inside bool, labels []string)
	walk = func(n any, inside bool, labels []string) {
		label := ""
		switch n := n.(type) {
		case *Return:
			found = true
		case *Jump:
			if n.Label != "" {
				found = found || !slices.Contains(labels, n.Label)
			} else {
				found = found || n.Go == token.BREAK && !inside
			}
		case *Range:
			inside, label = true, n.Loop.Label
		case *For:
			inside, label = true, n.Label
		case *Breakable:
			label = n.Label
			inside = inside || label == ""
		case *Select:
			inside = true
		case *Routine, *FuncLit:
			return
		}
		if label != "" {
			labels = append(labels[:len(labels):len(labels)], label)
		}
		children(n, func(n any) { walk(n, inside, labels) })
	}
	for _, s := range list {
		walk(s, false, nil)
	}
	return found
}

// selects handles select. Any of its cases may be the one that runs, so each is followed.
func (c Ctx) selects(s *Select, next func(Ctx) Term) Term {
	if !c.Owner {
		fail(s.At, "only a checked func can have a select")
	}
	// All channels, and all values to send, are worked out before it waits.
	var es []Expr
	for _, k := range s.Cases {
		switch d := k.Do.(type) {
		case *Send:
			es = append(es, d.Ch, d.X)
		case nil:
		default:
			es = append(es, received(d).X)
		}
	}
	return c.hoistAll(es, func(c Ctx, es []Expr) Term {
		from := c.receivesIn(s, es)
		c.selectWaits(s, es)
		for i, k := range s.Cases {
			var do []Stmt
			switch d := k.Do.(type) {
			case *Send:
				do, es = []Stmt{&Send{d.At, es[0], es[1], true}}, es[2:]
			case *Do:
				do, es = []Stmt{&Do{&Recv{At: d.Call.Pos(), X: es[0], Chosen: true}}}, es[1:]
			case *Assign:
				do, es = []Stmt{&Assign{At: d.At, Define: d.Define, Names: d.Names, Values: []Expr{&Recv{At: d.Values[0].Pos(), X: es[0], Chosen: true}}}}, es[1:]
			case *Store:
				do, es = []Stmt{&Store{d.At, d.Place, &Recv{At: d.Value.Pos(), X: es[0], Chosen: true}}}, es[1:]
			}
			out := func(c2 Ctx) Term { return next(c2.leave(c)) }
			in := c.inner()
			in.Break = out
			for _, ch := range from {
				if ch == nil {
					continue
				} else if k.Do == nil { // a channel that is closed is always ready
					in = in.goesOn(ch)
				} else if from[i] == nil || !equal(c.level(), from[i], ch) {
					in = in.passedOver(ch)
				}
			}
			in.stmts(append(do, k.Body.List...), out)
		}
		return done
	})
}

// received finds the receive in a case of a select.
func received(s Stmt) *Recv {
	switch s := s.(type) {
	case *Do:
		return s.Call.(*Recv)
	case *Assign:
		return s.Values[0].(*Recv)
	case *Store:
		return s.Value.(*Recv)
	}
	panic("received")
}

// neverClosed looks for a goroutine that goes on until a channel is closed, while we wait
// for it and are the only one who can close that.
func (c Ctx) neverClosed(at token.Pos, r *routine) {
	for _, d := range r.drains {
		for _, m := range c.Held {
			if isOpen(m.Type) && !m.Read && !c.Outer[m.ID] && equal(c.level(), m.Ptr, d.ptr) {
				fail(at, "deadlock: this waits for the goroutine started%s, whose loop%s only ends when %s is closed. Only this func can close it, and hasn't", c.onLine(r.at), c.onLine(d.at), c.show(m.Ptr))
			}
		}
	}
}

// receivesIn lists what each case of a select receives from, or nil. es is as in selectWaits.
func (c Ctx) receivesIn(s *Select, es []Expr) (from []Value) {
	for _, k := range s.Cases {
		if k.Do == nil {
			from = append(from, nil)
			continue
		}
		if _, sends := k.Do.(*Send); sends {
			from, es = append(from, nil), es[2:]
			continue
		}
		t, _ := c.infer(c.named(es[0]))
		from, es = append(from, eval(c.Env, t)), es[1:]
	}
	return from
}

// selectWaits notes what a select waits for, unless it has a default. es has the channels
// and values of its cases.
func (c Ctx) selectWaits(s *Select, es []Expr) {
	w := &wait{at: s.At, pick: true}
	for i, k := range s.Cases {
		if k.Do == nil {
			return
		}
		t, _ := c.infer(c.named(es[0]))
		ch := eval(c.Env, t)
		_, sends := k.Do.(*Send)
		es = es[1:]
		if sends {
			es = es[1:]
		}
		if isNilChan(ch) {
			continue
		}
		o := c.receiving(ch)
		if sends {
			o = c.sending(ch)
		}
		o.index = i
		w.on = append(w.on, o)
	}
	c.noteWait(w)
}
