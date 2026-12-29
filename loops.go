package main

// loops.go: loops that never end.
//
// The rest of the hang check is about waiting. A loop that runs for ever doesn't wait, and
// nobody else will ever hear of it. So every loop needs a reason to end:
//
//	for i < n                 found from the condition: i and n get closer every round
//	    decreases n - i       the same, if you have to say it. It may not go below 0, because
//	                          from there to the smallest int takes centuries
//	for x := range ...        a slice, a map or an int has an end, and a channel gets closed
//	for { x, ok := <-in }     also until in is closed, if ok decides about the next round
//	    until ended(ctx)      polling: somebody else ends it
//
// Two things have to be true for until ended(x):
//
// 1. x surely ends. That is the fact ends(x), which comes from a trusted func such as
// context.WithTimeout. For a channel, it's also enough that somebody closes it, and
// hangs.go looks for them, as if the loop were waiting for that.
//
// 2. After x has ended, there is at most one more round. For that, whoever goes round again
// has to show that x hadn't ended yet when the round began.
//
// What has ended stays ended. So if x hasn't ended at some moment, it hadn't at any moment
// before that either. That is why ended(x) is only allowed where it's denied, as in
//
//	trusted func (ctx context.Context) Err() error
//		ensures err != nil || !ended(ctx)
//
// It means that ctx hadn't ended when the call began, so it hadn't when the round began.
// Inside the checker, ended(x) also says at which moment. Say that a loop begins its round
// after moment a, at moment b. Then ended(x) at a implies ended(x) at b.

import (
	"go/token"
	"slices"
)

// ended says that x had ended when a func or a round began. at says which one.
func ended(x Value, at token.Pos) Value { return prim("ended", x, VLit{int64(at)}) }

// ripe is ended(ch) for a loop, which has less to show. If a select offers a receive from ch
// and takes another case, that's fine too. Once ch is closed, that receive is always
// possible, and Go picks one of the possible cases at random. So it can't be passed over
// for ever.
func ripe(ch Value, at token.Pos) Value { return prim("ripe", ch, VLit{int64(at)}) }

// passedOver learns that a select had a receive from ch, and took something else.
func (c Ctx) passedOver(ch Value) Ctx { return c.assume(ripe(ch, c.Moment), false) }

// endWord handles ends(x) and ended(x).
func (c Ctx) endWord(id *Ident, e *Call) (Term, Value) {
	if !c.Spec || !c.Owner && id.Name == "ended" {
		fail(id.At, "%s only makes sense in the contract of a checked func, or in until", id.Name)
	}
	if len(e.Args) != 1 {
		fail(id.At, "%s needs one argument, as in %s(ctx)", id.Name, id.Name)
	}
	t, _ := c.infer(e.Args[0])
	x := eval(c.Env, t)
	if id.Name == "ended" {
		return c.quote(ended(x, c.Moment)), vBool
	}
	return c.quote(prim("ends", x)), vBool
}

// surelyEnds reports whether ends(x) is known. For most channels, nothing is.
func (c Ctx) surelyEnds(x Value) bool {
	for _, f := range c.Facts {
		if mentions(f.V, "ends") {
			return c.proves(prim("ends", x))
		}
	}
	return false
}

// mentions reports whether op is in a condition, or in one that is part of it.
func mentions(v Value, op string) bool {
	switch v := v.(type) {
	case VPrim:
		return v.Op == op
	case VIf:
		return mentions(v.Cond, op) || mentions(v.Then, op) || mentions(v.Else, op)
	case VPi, VLam: // it may be in what goes for all values
		return true
	}
	return false
}

// onlyDenied reports an ended that isn't in a place like A || !ended(x).
func onlyDenied(e Expr, ensures bool) {
	mixed := false // in something other than && and ||
	var walk func(e any, denied bool)
	walk = func(e any, denied bool) {
		switch e := e.(type) {
		case *Not:
			walk(e.X, !denied)
			return
		case *Binary:
			if e.Op == token.LAND || e.Op == token.LOR {
				walk(e.L, denied)
				walk(e.R, denied)
				return
			}
		case *Call:
			if id, ok := e.Fn.(*Ident); ok && !e.Bracket && id.Name == "ended" {
				if !ensures {
					fail(id.At, "ended is only for ensures, and for a loop with until")
				}
				if !denied || mixed {
					fail(id.At, "ended can only be denied, as in  err != nil || !ended(ctx), because it may end at any time")
				}
			}
		}
		old := mixed
		mixed = true
		children(e, func(n any) { walk(n, false) })
		mixed = old
	}
	walk(e, false)
}

// goesOn learns that the channel ch isn't closed and empty.
func (c Ctx) goesOn(ch Value) Ctx {
	return c.assume(ended(ch, c.Moment), false).passedOver(ch)
}

// watches notes what may end, from the contract of a func.
func (c Ctx) watches(es []Expr) Ctx {
	in := c
	in.Spec = true
	for _, e := range es {
		visit(e, func(n any) {
			call, ok := n.(*Call)
			if !ok || len(call.Args) != 1 {
				return
			}
			if id, ok := call.Fn.(*Ident); ok && id.Name == "ended" {
				try(func() { // it may be about a result, which isn't there yet
					t, _ := in.infer(call.Args[0])
					c.Watched = append(c.Watched[:len(c.Watched):len(c.Watched)], eval(c.Env, t))
				})
			}
		})
	}
	return c
}

type (
	// way is a reason why a loop could end. It has to be there after every round.
	way struct {
		holds func(Ctx) bool
		on    Value // or nil: this channel has to be closed for it
		no    bool  // some round has shown that it isn't one
	}
	ending struct {
		s     *For
		ways  []*way
		again bool // there can be a second round
	}
)

// beginRound looks for reasons why the loop s could end. c is the start of any round.
func (c Ctx) beginRound(s *For) (Ctx, *ending) {
	e := &ending{s: s}
	if allowHangs || s.Finite {
		return c, e
	}
	value := func(c Ctx, x Expr) (Value, Value) {
		c.Spec = true
		t, ty := c.infer(x)
		return eval(c.Env, t), ty
	}
	before := c.Moment
	c.Moment = s.At
	add := func(x Expr) {
		v, ty := value(c, x)
		last := ended(v, s.At)
		if isChan(ty) {
			last = ripe(v, s.At)
		}
		w := &way{holds: func(c2 Ctx) bool {
			now, _ := value(c2, x)
			same := equal(c2.level(), now, v) || c2.proves(prim("==", now, v)) || c2.proves(prim("same", now, v))
			return same && c2.proves(negate(last))
		}}
		if isChan(ty) || c.mayEnd(ty) && !c.surelyEnds(v) {
			w.on = v
		} else {
			c.mustProve(x.Pos(), "that this surely ends", prim("ends", v))
		}
		e.ways = append(e.ways, w)
		c.Watched = append(c.Watched[:len(c.Watched):len(c.Watched)], v)
	}
	if s.Until != nil {
		add(s.Until)
	}
	if s.Decreases != nil {
		was, _ := value(c, s.Decreases)
		e.ways = append(e.ways, &way{holds: func(c2 Ctx) bool {
			is, _ := value(c2, s.Decreases)
			return c2.proves(prim("<", is, was)) && c2.proves(prim("<=", VLit{int64(0)}, was))
		}})
	}
	if s.Until == nil && s.Decreases == nil {
		c.closer(s.Cond, func(c Ctx, l, r Expr) (Value, Value, Value) {
			c.Spec = true
			lt, rt, ty := c.numbers(l, r)
			return eval(c.Env, lt), eval(c.Env, rt), ty
		}, func(f func(Ctx) Value) {
			e.ways = append(e.ways, &way{holds: func(c2 Ctx) bool { return c2.proves(f(c2)) }})
		})
		visit(s.Body, func(n any) {
			if r, ok := n.(*Recv); ok {
				try(func() { // it may be a variable from inside the loop
					if _, ty := value(c, r.X); receivable(ty) {
						add(r.X)
					}
				})
			}
		})
	}
	for _, x := range c.Watched {
		c = c.assume(implies(ended(x, before), ended(x, s.At)), true)
		c = c.assume(implies(ripe(x, before), ripe(x, s.At)), true)
		c = c.assume(implies(ripe(x, s.At), ended(x, s.At)), true)
	}
	return c, e
}

// endRound is where the loop goes on with the next round, if cond is true.
func (e *ending) endRound(c Ctx, cond Value) {
	if allowHangs || e.s.Finite {
		return
	}
	c = c.assume(cond, true)
	if c.proves(VLit{false}) {
		return
	}
	e.again = true
	for _, w := range e.ways {
		w.no = w.no || !w.holds(c)
	}
}

// surely reports a loop that may never end. c is the start of any round.
func (e *ending) surely(c Ctx) {
	if !e.again {
		return
	}
	s := e.s
	i := slices.IndexFunc(e.ways, func(w *way) bool { return !w.no })
	if i >= 0 {
		if ch := e.ways[i].on; ch != nil && !isNilChan(ch) {
			// Others may wait for this loop to receive or to send. If that's what a round
			// begins with, it gets to it.
			on := []option{{point: point{forShut, c.nameOf(ch)}, ch: ch}}
			if o := c.receiving(ch); o.kind == forValue {
				// More is coming, so there's always a value to take or a goroutine that will send
				// one. Taking it leaves one less, so that can't go on for ever either.
				on[0] = o
			}
			on = append(on, c.firstWaits(s.Body.List)...)
			c.waitsFor(s.At, on...)
			return
		} else if ch == nil {
			return
		}
	}
	switch {
	case s.Until != nil:
		fail(s.Until.Pos(), "this loop may never end: can't prove that there is no next round after %s has ended", c.source(s.Until))
	case s.Decreases != nil:
		fail(s.Decreases.Pos(), "this loop may never end: can't prove that this gets smaller every round, and that a round with a next one begins at 0 or more")
	}
	fail(s.At, "this loop may never end, because nothing says what ends it\n    if it counts, say which number gets smaller every round:  decreases n\n    if it polls, say what stops it:  until ended(ctx), or until ended(ch) for a channel that gets closed")
}

// source shows an expression with the value that it has here.
func (c Ctx) source(x Expr) string {
	c.Spec = true
	t, _ := c.infer(x)
	return c.show(eval(c.Env, t))
}

// firstWaits lists the channels that a round may receive from or send on before it does
// anything else.
func (c Ctx) firstWaits(list []Stmt) (on []option) {
	for len(list) > 0 {
		b, ok := list[0].(*Block)
		if !ok {
			break
		}
		list = b.List
	}
	if len(list) == 0 {
		return nil
	}
	var from []*Recv
	var to []*Send
	switch s := list[0].(type) {
	case *Select:
		for _, k := range s.Cases {
			if k.Do == nil {
				continue
			}
			if d, sends := k.Do.(*Send); sends {
				to = append(to, d)
			} else {
				from = append(from, received(k.Do))
			}
		}
	case *Send:
		to = append(to, s)
	case *Assign:
		if len(s.Values) == 1 {
			if r, ok := s.Values[0].(*Recv); ok {
				from = append(from, r)
			}
		}
	}
	c.Spec = true
	for _, r := range from {
		try(func() {
			t, _ := c.infer(r.X)
			ch := eval(c.Env, t)
			on = append(on, option{point: point{forClose, c.nameOf(ch)}, ch: ch, loop: true})
		})
	}
	for _, d := range to {
		try(func() {
			t, _ := c.infer(d.Ch)
			o := c.sending(eval(c.Env, t))
			o.loop = true
			on = append(on, o)
		})
	}
	return on
}

// closer finds comparisons in the condition of a loop. For l < r, l goes up while r
// doesn't, or r goes down while l doesn't. There are finitely many ints, and comparing them
// means that a wrap-around doesn't count, so that can't go on for ever.
//
// It has to be the same comparison every round. In  i < n && j < n, one round could move i
// and take j back, and the next one the other way around.
func (c Ctx) closer(cond Expr, value func(c Ctx, l, r Expr) (Value, Value, Value), found func(func(Ctx) Value)) {
	b, ok := cond.(*Binary)
	if !ok {
		return
	}
	l, r := b.L, b.R
	switch b.Op {
	case token.LAND:
		c.closer(l, value, found)
		c.closer(r, value, found)
		return
	case token.GTR, token.GEQ:
		l, r = r, l
	case token.LSS, token.LEQ:
	default:
		return
	}
	lo, ro, ty := value(c, l, r)
	if !isNum(ty) && !isFloat(ty) {
		return
	}
	less := func(op string, a, b Value) Value {
		if isUnsigned(ty) {
			op = "u" + op
		} else if isFloat(ty) { // there are finitely many of those too
			op = "f" + op
		}
		return prim(op, a, b)
	}
	found(func(c2 Ctx) Value {
		ln, rn, _ := value(c2, l, r)
		return either(both(less("<", lo, ln), less("<=", rn, ro)), both(less("<=", lo, ln), less("<", rn, ro)))
	})
}
