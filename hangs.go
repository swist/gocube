package main

// hangs.go: programs in which somebody waits for ever.
//
// Everything that can wait in Go waits for somebody else to do something:
//
//	x := <-ch      somebody has to send on ch, or close it
//	ch <- x        somebody has to receive, unless there is room
//	mu.Lock()      whoever has it has to unlock it
//	wg.Wait()      its goroutines have to end
//
// So there are two questions, and a program can only hang if one has a bad answer.
//
// Is there anybody? This goes by what each func and goroutine leaves undone when it ends:
// a channel that it should have closed, or one that nobody receives from any more.
//
// Can they get there? Whoever has to do something may be waiting too, for something else.
// That gives a graph, with an arrow from a to b if somebody who has to deal with a may
// wait for b first. If everybody is stuck, then following the arrows never ends, so there
// is a circle. Without circles, somebody can always go on.
//
// A blocked send and a blocked receive on the same channel can't exist at the same time.
// So there is no arrow for a receiver of ch who waits for ch itself, and the same for
// senders. Without this rule, no channel would be allowed at all.
//
// It takes one step more if a WaitGroup is in between. Say that somebody receives until ch is
// closed, and a goroutine closes it after wg.Wait(). Then the goroutines of wg can't be stuck
// where they could send on ch, so there is no arrow from there to what else they wait for.
//
// While the checker follows a func, it only writes down who waits, and what they still
// have to do then. The graph comes after that, for the whole package, because it takes
// what other funcs do as well. For each func, all that matters to its callers is worked
// out once: what it may wait for, and the arrows between what they know about.
//
// Mutexes go by the struct that they are in, so there is one order for all of them.
//
// Not covered: what ordinary Go does with the channels that it
// passes in or gets.

import (
	"cmp"
	"fmt"
	"go/token"
	"maps"
	"slices"
	"strings"
)

// allowHangs turns this off, for tests that are about something else.
var allowHangs = false

// What is waited for. Each is about a channel, except the last two.
const (
	forValue = "value" // one of the values that are promised
	forClose = "close" // a value, or that it's closed
	forShut  = "shut"  // that it's closed, whatever comes before: this is what a loop waits for
	forRoom  = "room"  // that a value can be sent
	forDrain = "drain" // that somebody receives
	forLock  = "lock"
	forGroup = "group"
)

// point is something to wait for. Of is the name of a channel, a mutex or a WaitGroup.
//
//	@12       made at that position
//	12/0      a result of the call there
//	param 0   a parameter of this func
//	result 0  a result of it
//	in T.F    any channel that is in the field F of a T
//	?         one that nothing is known about
type point struct{ kind, of string }

const unknownChan = "?"

type (
	// funcLog is what one func has written down.
	funcLog struct {
		name     string
		trusted  bool
		waits    []*wait
		main     *thread
		params   []int // which parameters are the candidates of main, or -1
		undone   []undone
		same     [][2]string // names for the same channel
		transit  []transit
		promised map[string]bool // there is a promise about it
		tight    map[string]bool // but the promise may be more than there is room for
		made     []string
		show     map[string]string // what the names are in the source
		ends     map[string]bool   // which names are for something that ends, but isn't a channel
		links    []link            // who ends what
	}

	// thread is one goroutine, or the func itself, each time the checker follows it.
	thread struct {
		log   *funcLog
		who   string
		at    token.Pos // where it was started
		group string    // the WaitGroup that it's in
		waits []*wait
		cands []Value // the channels that it could receive from until they are closed
		names []string
		late  []func(uses map[int]bool)
		ends  [][][]excuse // for each of its ends and each of cands, what makes that sure
	}

	wait struct {
		at    token.Pos
		who   string
		main  bool
		group string
		run   token.Pos // where this goroutine was started
		on    []option  // more than one for a select
		pick  bool      // it's a select
		call  *called   // instead of on
		owes  []owe
	}
	option struct {
		point
		index int
		ch    Value
		own   string // the name of just this channel
		loop  bool   // a loop gets here every round, but it isn't stuck here
	}
	called struct {
		fn            string
		args, results []string // the names of those that are channels, or empty
		vals          []Value
		own           []string // the names of just these channels
		left          []cell   // what the caller still has while it runs
	}

	// owe is something that others may be waiting for, and that this goroutine has to do.
	owe struct {
		point
		ch     Value
		unless []excuse
		same   []bool // whether the options, or the arguments of the call, are this channel
		cell   int
		outer  bool    // it's from the code around this goroutine, so it depends on
		whole  bool    // whether the goroutine takes it over, or only
		loan   bool    // borrows it
		cand   int     // or whether it drains this one, if it isn't 0
		by     *thread // the one that does
		sure   bool    // it still has to send one, or to close it

		// If this waits for a WaitGroup: what its goroutines, by where they were started, call
		// this channel.
		in map[token.Pos][]string
	}

	// excuse is a reason why somebody else surely receives all from a channel.
	excuse struct {
		now   bool // it's done
		fn    string
		param int     // this func was called with it
		run   *thread // this goroutine was started
		cand  int
		maybe token.Pos // not a reason: a goroutine would, but maybe it isn't started here
	}

	undone struct {
		of     string
		what   string
		at     token.Pos
		who    string
		unless []excuse
		after  []string // whoever leaves this undone has received all from these before
	}

	// transit is a channel that has to be closed by whoever receives a value from another.
	transit struct {
		of, by string
		at     token.Pos
		who    string
	}

	passed struct {
		ch    Value
		fn    string
		param int
	}
	namedChan struct {
		ch   Value
		name string
	}
)

// What may be left undone.
const (
	notClosed  = "never closed"
	notAllSent = "not all sent"
	notDrained = "not drained"
	putAway    = "put away"
	notKnown   = "not known"
	notShut    = "maybe not closed" // but something comes each time that somebody asks for it,
	notMore    = "maybe no more"    // or as often as its contract says
)

// ---- Writing it down

func (c Ctx) logging() bool { return c.Thread != nil }

// nameChan gives a channel a name, unless it has one.
func (c Ctx) nameChan(ch Value, name string) Ctx {
	if c.ownName(ch) != unknownChan {
		return c
	}
	n := len(c.Chans)
	c.Chans = append(c.Chans[:n:n], namedChan{ch, name})
	return c
}

// nameOf is the name of a channel, or of something that it ends with. See cancel.go.
func (c Ctx) nameOf(ch Value) string {
	name := c.ownName(ch)
	if name != unknownChan || isNilChan(ch) || len(c.Enders) == 0 {
		return name
	}
	if by := c.endedBy(ch); len(by) > 0 {
		return by[0]
	}
	return c.fieldName(ch)
}

func (c Ctx) ownName(ch Value) string {
	for _, n := range c.Chans {
		if equal(c.level(), n.ch, ch) {
			if c.logging() {
				// A new one has no variable yet, but it may get one.
				if old := c.Thread.log.show[n.name]; old == "" || strings.Contains(old, " ") && !strings.HasPrefix(n.name, "in ") {
					c.Thread.log.show[n.name] = c.show(ch)
				}
			}
			return n.name
		}
	}
	return unknownChan
}

func isNilChan(ch Value) bool {
	p, ok := ch.(VPrim)
	return ok && p.Op == "nil"
}

// waitsFor notes that something here may wait.
func (c Ctx) waitsFor(at token.Pos, on ...option) {
	c.noteWait(&wait{at: at, on: on})
}

func (c Ctx) noteWait(w *wait) {
	if !c.logging() || c.proves(VLit{false}) {
		return
	}
	for i, o := range w.on {
		if (i == 0 || w.pick) && receives(o.kind) && o.ch != nil && c.surelyEnds(o.ch) {
			return // it's closed some time, whatever anybody here does
		}
	}
	w.who, w.run = c.Thread.who, c.Thread.at
	for i, o := range w.on {
		if o.ch != nil {
			w.on[i].own = c.ownName(o.ch)
		}
	}
	if w.call != nil {
		for _, v := range w.call.vals {
			name := unknownChan
			if v != nil {
				name = c.ownName(v)
			}
			w.call.own = append(w.call.own, name)
		}
	}
	w.owes = c.owes(w)
	c.Thread.waits = append(c.Thread.waits, w)
}

// sending and receiving are the options of a select, or of a statement by itself.
func (c Ctx) sending(ch Value) option {
	return option{point: point{forRoom, c.ownName(ch)}, ch: ch}
}

func (c Ctx) receiving(ch Value) option {
	kind := forClose
	if i := c.find(end(ch)); i >= 0 && c.proves(prim("<", VLit{int64(0)}, c.Held[i].Val)) {
		kind = forValue
	}
	return option{point: point{kind, c.nameOf(ch)}, ch: ch}
}

// owes lists what this goroutine has to do, and hasn't done yet.
func (c Ctx) owes(w *wait) (out []owe) {
	add := func(o owe) {
		if o.ch != nil {
			vals := []Value{}
			for _, x := range w.on {
				vals = append(vals, x.ch)
			}
			if w.call != nil {
				vals = w.call.vals
			}
			for _, v := range vals {
				o.same = append(o.same, v != nil && equal(c.level(), v, o.ch))
			}
			if len(w.on) == 1 && w.on[0].kind == forGroup {
				o.in = c.calledIn(w.on[0].of, o.ch)
			}
		}
		out = append(out, o)
	}
	// Nobody else can be sending yet, so nobody waits for us to receive.
	alone := func(ch Value) bool {
		for _, x := range w.on {
			if x.kind == forRoom && equal(c.level(), x.ch, ch) {
				return false
			}
		}
		if w.call != nil && slices.ContainsFunc(w.call.vals, func(v Value) bool { return v != nil && equal(c.level(), v, ch) }) {
			return false // the call may be sending
		}
		held := c.Held
		if w.call != nil {
			held = w.call.left
		}
		return slices.ContainsFunc(held, func(m cell) bool {
			return isOpen(m.Type) && !m.Read && !c.Outer[m.ID] && len(m.Readers) == 0 && equal(c.level(), m.Ptr, ch)
		})
	}
	if c.InFunc && !slices.ContainsFunc(w.on, func(o option) bool { return o.point == anyFunc }) {
		add(owe{point: anyFunc, whole: true, loan: true})
	}
	for _, m := range c.Held {
		o := owe{cell: m.ID, outer: c.Outer[m.ID]}
		switch {
		case m.mustUnlock():
			o.point, o.whole, o.loan = point{forLock, m.Type.(VData).D.Name}, true, true
			add(o)
		case isOpen(m.Type):
			o.ch = m.Ptr
			name := c.nameOf(m.Ptr)
			// If a call takes this over, what it waits for with it is noted there.
			taken := w.call != nil && !slices.ContainsFunc(w.call.left, func(l cell) bool { return l.ID == m.ID })
			if !m.Read && !taken {
				o.point, o.whole, o.sure = point{forClose, name}, true, !w.gets(c, m.Ptr)
				add(o)
			}
			if m.counts() && (o.outer || m.Read || !c.proves(prim("==", m.Val, VLit{int64(0)}))) {
				o.point, o.whole, o.loan = point{forValue, name}, true, true
				o.sure = !w.gets(c, m.Ptr) && c.proves(prim("<", VLit{int64(0)}, m.Val))
				add(o)
			}
		case isComing(m.Type):
			ch := m.Ptr.(VPrim).Args[0]
			if alone(ch) || !o.outer && c.proves(prim("==", m.Val, VLit{int64(0)})) {
				continue
			}
			o.ch, o.point = ch, point{forDrain, c.nameOf(ch)}
			if o.outer {
				o.loan = true
				add(o)
				o.loan = false
			}
			o.whole, o.unless = true, c.clears(ch)
			add(o)
		}
	}
	for _, ch := range c.Duties {
		if !alone(ch) {
			add(owe{point: point{forDrain, c.nameOf(ch)}, ch: ch, unless: c.clears(ch)})
		}
	}
	for i, ch := range c.Thread.cands {
		if c.Thread.log.main != c.Thread {
			add(owe{point: point{forDrain, c.nameOf(ch)}, ch: ch, unless: c.clears(ch), cand: i + 1, by: c.Thread})
		}
	}
	return out
}

// calledIn gives the names that the goroutines of a WaitGroup have for ch, by where they
// were started. If some of those may be other channels, it leaves them out. A place that
// isn't there hasn't started any yet.
func (c Ctx) calledIn(group string, ch Value) map[token.Pos][]string {
	all := map[token.Pos][]string{}
	for _, r := range c.Begun {
		if r.run.log == nil || r.run.group != group {
			continue
		}
		is := map[string]bool{}
		for i, x := range r.run.cands {
			n := r.run.names[i]
			before, seen := is[n]
			is[n] = (before || !seen) && i < r.common && equal(c.level(), x, ch)
		}
		var names []string
		old, seen := all[r.at]
		for _, n := range slices.Sorted(maps.Keys(is)) {
			if is[n] && (!seen || slices.Contains(old, n)) {
				names = append(names, n)
			}
		}
		all[r.at] = names
	}
	return all
}

// clears collects reasons why others surely receive all that is sent on ch.
func (c Ctx) clears(ch Value) (out []excuse) {
	if c.isDrained(ch) {
		return []excuse{{now: true}}
	}
	// If there's a promise, and this goroutine has received all that was left, then that's as good.
	if i := c.find(end(ch)); i >= 0 && c.proves(prim("==", c.Held[i].Val, VLit{int64(0)})) {
		return []excuse{{now: true}}
	}
	for _, p := range c.Passed {
		if equal(c.level(), p.ch, ch) {
			out = append(out, excuse{fn: p.fn, param: p.param})
		}
	}
	for _, r := range c.Begun {
		for i, o := range r.run.cands {
			if i >= r.common || !equal(c.level(), o, ch) || !r.run.mayDrain(i) {
				continue
			}
			if c.Ran[r.at] != nil && c.proves(c.Ran[r.at]) {
				out = append(out, excuse{run: r.run, cand: i})
			} else {
				out = append(out, excuse{maybe: r.at})
			}
		}
	}
	return out
}

func (r *thread) mayDrain(i int) bool {
	return slices.ContainsFunc(r.ends, func(e [][]excuse) bool { return len(e[i]) > 0 })
}

// begins is a new goroutine, or the func itself.
func (c Ctx) begins(who, group string, log *funcLog) *thread {
	r := &thread{log: log, who: who, group: group}
	for _, n := range c.Chans {
		r.cands, r.names = append(r.cands, n.ch), append(r.names, n.name)
	}
	return r
}

// ended notes where a goroutine or func can end, or go on for ever. gives has what it
// returns. uses is what a goroutine has used.
func (c Ctx) ended(at token.Pos, gives []Value) {
	if !c.logging() || c.proves(VLit{false}) {
		return
	}
	var end [][]excuse
	for _, ch := range c.Thread.cands {
		end = append(end, c.clears(ch))
	}
	c.Thread.ends = append(c.Thread.ends, end)
	c.leavesUndone(at, c.Held, c.Duties, gives)
}

// leavesUndone notes what nobody can do any more, because the right to do it is lost here.
func (c Ctx) leavesUndone(at token.Pos, held []cell, duties, gives []Value) {
	if !c.logging() || c.proves(VLit{false}) {
		return
	}
	// What a goroutine takes from the code around it is only known at its end.
	c.Thread.late = append(c.Thread.late, func(uses map[int]bool) {
		c.Uses = uses
		c.leftUndone(at, held, duties, gives)
	})
}

func (c Ctx) leftUndone(at token.Pos, held []cell, duties, gives []Value) {
	log := c.Thread.log
	put := func(ch Value, what string, unless []excuse) {
		log.undone = append(log.undone, undone{c.nameOf(ch), what, at, c.Thread.who, unless, c.emptied(held)})
	}
	for _, m := range held {
		more, used := c.Uses[m.ID]
		if m.Read || c.Outer[m.ID] && !(used && more) || m.Unless != nil && c.proves(m.Unless) {
			continue
		}
		none := m.counts() && c.proves(prim("==", m.Val, VLit{int64(0)}))
		if isOpen(m.Type) && m.counts() && !none {
			put(m.Ptr, notAllSent, nil)
		} else if isOpen(m.Type) {
			put(m.Ptr, notClosed, nil)
		} else if isComing(m.Type) && !none {
			ch := m.Ptr.(VPrim).Args[0]
			put(ch, notDrained, c.clears(ch))
		}
	}
	for _, ch := range duties {
		if !slices.ContainsFunc(gives, func(v Value) bool { return equal(c.level(), v, ch) }) {
			put(ch, notDrained, c.clears(ch))
		}
	}
}

// finish is done when all ways through r have been followed. uses says what it used.
func (r *thread) finish(uses map[int]bool) {
	for _, w := range r.waits {
		w.main, w.group = r.log.main == r, r.group
		w.owes = slices.DeleteFunc(w.owes, func(o owe) bool {
			if o.cand > 0 {
				return !r.mayDrain(o.cand - 1)
			}
			more, used := uses[o.cell]
			return o.outer && !(used && (more && o.whole || !more && o.loan))
		})
		r.log.waits = append(r.log.waits, w)
	}
	for _, f := range r.late {
		f(uses)
	}
	r.waits, r.late = nil, nil
}

// roundEnds notes what a round of a loop loses, because the next one starts without it.
func (c Ctx) roundEnds(at token.Pos, top Ctx, base []cell) {
	if !c.logging() {
		return
	}
	var lost []cell
	for _, m := range c.Held {
		if !c.among(base, m) {
			lost = append(lost, m)
		}
	}
	c.leavesUndone(at, lost, c.Duties[len(top.Duties):], nil)
}

// movesInto notes that a struct takes the right to close ch with it.
func (c Ctx) movesInto(at token.Pos, ch Value, field string) {
	if !c.logging() || c.InStruct == "" {
		return
	}
	log, name, in := c.Thread.log, c.nameOf(ch), "in "+c.InStruct+"."+field
	log.same = append(log.same, [2]string{name, in})
	log.show[in] = field + " of " + c.InStruct
	if c.Via != "" {
		log.transit = append(log.transit, transit{in, c.Via, at, c.Thread.who})
	}
	if c.Stores {
		log.undone = append(log.undone, undone{in, putAway, at, c.Thread.who, nil, nil})
	}
}

// newLog starts what bodyOf writes down.
func (ck *Checker) newLog(d *Decl) *funcLog {
	log := &funcLog{name: d.Name, trusted: d.Body == nil, show: map[string]string{}, ends: map[string]bool{}, promised: map[string]bool{}, tight: map[string]bool{}}
	if ck.Logs == nil {
		ck.Logs = map[string]*funcLog{}
	}
	ck.Logs[d.Name] = log
	return log
}

// arrives handles arrives(ch), which says about a trusted func that a receive from its
// result ends.
func (c Ctx) arrives(id *Ident, e *Call) (Term, Value) {
	if !c.Spec || !c.Owner {
		fail(id.At, "arrives only makes sense in what a trusted func ensures")
	}
	if len(e.Args) != 1 {
		fail(id.At, "arrives needs one argument, as in arrives(result)")
	}
	if _, ty := c.infer(e.Args[0]); !receivable(ty) {
		fail(e.Args[0].Pos(), "arrives needs a channel to receive from, but this has type %s", c.show(ty))
	}
	return TLit{true}, vBool
}

// believed notes what nobody says about the channels that a trusted func gives.
// Those that skip says are noted by their callers.
func (l *funcLog) believed(d *Decl, names []string, skip func(int) bool) {
	for i, n := range names {
		said, arrives, counts := skip(i), false, countsComing(d.Ensures, n)
		for _, e := range conjuncts(d.Ensures) {
			if call, ok := e.(*Call); ok && !call.Bracket && len(call.Args) == 1 {
				f, _ := call.Fn.(*Ident)
				x, _ := call.Args[0].(*Ident)
				arrives = arrives || f != nil && x != nil && f.Name == "arrives" && x.Name == n
			}
		}
		if !said {
			what := notKnown
			if arrives && counts {
				what = notMore
			} else if arrives {
				what = notShut
			}
			l.undone = append(l.undone, undone{fmt.Sprint("result ", i), what, d.At, d.Name, nil, nil})
		}
	}
}

// ---- The graph

type (
	// step is an arrow, or a wait that has to end. At is where the waiting is.
	step struct {
		from, to point
		at       token.Pos
		who      string // who has to deal with from, and waits for to
		path     []step // if this stands for several
	}
	need struct {
		point
		at    token.Pos
		who   string
		via   string   // the func that was called, if the waiting is in there
		while []string // whoever waits still has to send on these, or to close them
		stays bool     // it's a goroutine that waits, and this func may return before that

		also string // as in await
	}

	// await is a wait for a point, and what else would let whoever waits go on.
	await struct {
		point
		also string // ways to a parameter, as text
	}
	// chance is something that would let somebody go on who is waiting.
	chance struct {
		kind string
		own  string // the name of just this channel
		i    int    // which option or argument it is
		loop bool
	}
	// blocked is somebody who waits for a point, and would take any of the ways out.
	blocked struct {
		point
		at   token.Pos
		via  string
		ways []chance
	}

	// summary is what callers have to know about a func.
	summary struct {
		steps  map[[2]point]step
		needs  map[point]need
		waits  map[await]need // for what it waits before it returns
		undone map[[2]string]undone
		tight  map[string]bool
		same   map[[2]string]bool
	}

	hangs struct {
		*Checker
		logs   []*funcLog
		sums   map[string]*summary
		takes  map[string]bool // fn/param: it surely sees to it that this is drained
		picks  map[token.Pos]int
		counts map[token.Pos]int  // of options of a select
		by     map[string]int     // which of its links something ends with
		wrong  map[token.Pos]bool // where check found that somebody may wait for ever, and
		// whether that is because nobody would ever do something, and not because of a circle
	}

	// graph is a func, with what the funcs that it calls do.
	graph struct {
		*hangs
		log    *funcLog
		up     map[string]string // names for the same channel, as a tree
		steps  map[[2]point]step
		needs  []need
		waits  []need
		undone []undone
		tight  map[string]bool
	}
)

func (s *summary) size() int {
	return len(s.steps) + len(s.needs) + len(s.waits) + len(s.undone) + len(s.tight) + len(s.same)
}

// noHangs reports the first place in each func where somebody may wait for ever.
func (ck *Checker) noHangs() []*Error {
	if allowHangs || len(ck.Logs) == 0 {
		return nil
	}
	h := &hangs{Checker: ck, takes: map[string]bool{}, picks: map[token.Pos]int{}, counts: map[token.Pos]int{}, by: map[string]int{}}
	for _, name := range slices.Sorted(maps.Keys(ck.Logs)) {
		l := ck.Logs[name]
		h.logs = append(h.logs, l)
		for _, w := range l.waits {
			for _, o := range w.on {
				h.counts[w.at] = max(h.counts[w.at], o.index+1)
			}
			if !w.pick {
				delete(h.counts, w.at)
			}
		}
	}
	for again := true; again; {
		again = false
		for _, l := range h.logs {
			if l.main == nil {
				continue
			}
			for i, ch := range l.main.cands {
				name := fmt.Sprint(l.name, "/", l.params[i])
				if ch != nil && l.params[i] >= 0 && !h.takes[name] && h.drains(l.main, i) {
					h.takes[name], again = true, true
				}
			}
		}
	}
	links := map[string]int{}
	for _, l := range h.logs {
		for _, k := range l.links {
			links[linkKey(k)] = len(k.by)
		}
	}
	// One option of a select is enough, and one reason to end. Which one, is found by trying.
	type choice struct {
		n   int
		set func(int) // which one to take
		now int
	}
	var all []*choice
	for _, k := range slices.Sorted(maps.Keys(links)) {
		all = append(all, &choice{n: links[k], set: func(i int) { h.by[k] = i }})
	}
	for _, at := range slices.Sorted(maps.Keys(h.counts)) {
		all = append(all, &choice{n: h.counts[at], set: func(i int) { h.picks[at] = i }})
	}
	best := h.check()
	left := h.score()
	try := func(k *choice, i int) bool {
		k.set(i)
		now := h.check()
		if n := h.score(); n < left || n == left && len(now) < len(best) {
			best, left, k.now = now, n, i
			return true
		}
		return false
	}
	for again := true; again && len(best) > 0; {
		again = false
		for _, k := range all {
			for i := 0; i < k.n && len(best) > 0; i++ {
				again = i != k.now && try(k, i) || again
			}
			k.set(k.now)
		}
		if again || len(all) > 12 {
			continue
		}
		// Sometimes it takes two at once.
		for a, k := range all {
			for i := 0; i < k.n && len(best) > 0 && !again; i++ {
				if i == k.now {
					continue
				}
				for _, l := range all[a+1:] {
					for j := 0; j < l.n && !again; j++ {
						k.set(i)
						if j != l.now && try(l, j) {
							again, k.now = true, i
						}
					}
					l.set(l.now)
				}
			}
			k.set(k.now)
		}
	}
	// Whoever is nearest should have ended it, so that's the best thing to complain about.
	for _, k := range all[:len(links)] {
		if len(best) > 0 && k.now > 0 {
			k.set(0)
			if now := h.check(); h.score() <= left {
				best, left, k.now = now, h.score(), 0
			}
			k.set(k.now)
		}
	}
	return best
}

// score is lower if less is wrong. A circle says more than that there is nobody, so that is
// what a choice should end in if both are possible.
func (h *hangs) score() int {
	n := 0
	for _, nobody := range h.wrong {
		n += 1000
		if nobody {
			n++
		}
	}
	return n
}

func (h *hangs) drains(r *thread, i int) bool {
	for _, e := range r.ends {
		if !h.sure(e[i]) {
			return false
		}
	}
	return len(r.ends) > 0
}

func (h *hangs) sure(list []excuse) bool {
	return slices.ContainsFunc(list, func(k excuse) bool {
		return k.now || k.fn != "" && h.takes[fmt.Sprint(k.fn, "/", k.param)] || k.run != nil && h.drains(k.run, k.cand)
	})
}

func (h *hangs) check() []*Error {
	h.sums, h.wrong = map[string]*summary{}, map[token.Pos]bool{}
	graphs := map[string]*graph{}
	for size, last := 0, -1; size != last; {
		last, size = size, 0
		for _, l := range h.logs {
			g := h.graph(l)
			graphs[l.name] = g
			h.sums[l.name] = g.summary()
			size += h.sums[l.name].size()
		}
		size++
	}
	// What is about mutexes and fields goes for all funcs, whoever calls them.
	all := &graph{hangs: h, log: &funcLog{show: map[string]string{}, ends: map[string]bool{}}, up: map[string]string{}, steps: map[[2]point]step{}, tight: map[string]bool{}}
	for _, l := range h.logs {
		s := h.sums[l.name]
		for _, k := range slices.SortedFunc(maps.Keys(s.steps), comparePairs) {
			if k[0].everywhere() && k[1].everywhere() {
				all.step(s.steps[k])
			}
		}
		for _, k := range slices.SortedFunc(maps.Keys(s.needs), comparePoints) {
			if k.everywhere() {
				all.needs = append(all.needs, s.needs[k])
			}
		}
		for _, u := range s.undone {
			if strings.HasPrefix(u.of, "in ") {
				all.undone = append(all.undone, u)
				all.log.show[u.of] = l.show[u.of]
			}
		}
		for of := range s.tight {
			if strings.HasPrefix(of, "in ") {
				all.tight[of] = true
			}
		}
		for k, v := range l.show {
			if strings.HasPrefix(k, "in ") {
				all.log.show[k], all.log.ends[k] = v, l.ends[k]
			}
		}
	}
	all.connect()
	var out, others []*Error // others are about what more than one func does
	for _, l := range h.logs {
		g := graphs[l.name]
		e := g.problem()
		own := e != nil
		if !own {
			for _, k := range slices.SortedFunc(maps.Keys(all.steps), comparePairs) {
				g.step(all.steps[k])
			}
			e = g.problem()
		}
		if own {
			out = append(out, e)
		} else if e != nil {
			others = append(others, e)
		}
	}
	if e := all.problem(); e != nil && len(out)+len(others) == 0 {
		others = append(others, e)
	}
	for _, list := range [][]*Error{out, others} {
		slices.SortStableFunc(list, func(a, b *Error) int { return cmp.Compare(a.Pos, b.Pos) })
	}
	return append(out, others...)
}

func comparePoints(a, b point) int {
	return cmp.Or(strings.Compare(a.kind, b.kind), strings.Compare(a.of, b.of))
}
func comparePairs(a, b [2]point) int {
	return cmp.Or(comparePoints(a[0], b[0]), comparePoints(a[1], b[1]))
}

// everywhere reports whether p means the same in every func.
func (p point) everywhere() bool { return p.kind == forLock || strings.HasPrefix(p.of, "in ") }

// visible reports whether callers know the channel too.
func visible(name string) bool {
	return strings.HasPrefix(name, "param ") || strings.HasPrefix(name, "result ") || strings.HasPrefix(name, "in ")
}

func (g *graph) root(name string) string {
	for g.up[name] != "" {
		name = g.up[name]
	}
	return name
}

func (g *graph) join(a, b string) {
	if a, b = g.root(a), g.root(b); a != b {
		// The name that is easiest to show stays.
		if g.log.show[a] == "" || strings.HasPrefix(a, "result ") {
			a, b = b, a
		}
		g.up[b] = a
	}
}

func (g *graph) at(p point) point {
	if p.kind == forLock || p.kind == forGroup {
		return p
	}
	return point{p.kind, g.root(p.of)}
}

func (g *graph) step(s step) {
	s.from, s.to = g.at(s.from), g.at(s.to)
	if _, ok := g.steps[[2]point{s.from, s.to}]; !ok {
		g.steps[[2]point{s.from, s.to}] = s
	}
}

func (h *hangs) graph(l *funcLog) *graph {
	g := &graph{hangs: h, log: l, up: map[string]string{}, steps: map[[2]point]step{}, tight: map[string]bool{}}
	// First which channels are the same, because all the rest goes by that.
	for _, s := range l.same {
		g.join(s[0], s[1])
	}
	for _, k := range l.links {
		if by := k.by[h.by[linkKey(k)]]; by != "" {
			g.join(k.name, by)
		}
	}
	for _, w := range l.waits {
		if w.call == nil || h.sums[w.call.fn] == nil {
			continue
		}
		for _, s := range slices.SortedFunc(maps.Keys(h.sums[w.call.fn].same), func(a, b [2]string) int {
			return cmp.Or(strings.Compare(a[0], b[0]), strings.Compare(a[1], b[1]))
		}) {
			if a, b := w.call.name(s[0]), w.call.name(s[1]); a != "" && b != "" {
				g.join(a, b)
			}
		}
	}
	for _, name := range l.made {
		if (!l.promised[name] || l.tight[name]) && !g.Roomy[name] {
			g.tight[g.root(name)] = true
		}
	}
	for _, u := range l.undone {
		if !h.sure(u.unless) {
			u.of = g.root(u.of)
			g.undone = append(g.undone, u)
		}
	}
	g.tight[g.root(unknownChan)] = true
	for _, t := range l.transit {
		for _, kind := range []string{forClose, forShut, forValue} {
			g.step(step{from: point{kind, t.of}, to: point{forDrain, t.by}, at: t.at, who: "whoever receives it"})
		}
		g.needs = append(g.needs, need{point: g.at(point{forDrain, t.by}), at: t.at, who: t.who})
	}
	for _, w := range l.waits {
		g.wait(w)
	}
	g.connect()
	return g
}

// name translates a name from the func that is called. It's empty if that isn't a channel.
func (k *called) name(of string) string {
	var i int
	if n, _ := fmt.Sscanf(of, "param %d", &i); n == 1 {
		return k.args[i]
	} else if n, _ := fmt.Sscanf(of, "result %d", &i); n == 1 {
		return k.results[i]
	}
	return of
}

func (k *called) point(p point) (point, bool) {
	if p.kind == forLock {
		return p, true
	}
	of := k.name(p.of)
	return point{p.kind, of}, of != ""
}

// blocked lists what w may wait for.
func (g *graph) blocked(w *wait) (out []blocked) {
	if w.call == nil {
		if len(w.on) == 0 {
			return nil
		}
		b := blocked{point: w.on[0].point, at: w.at}
		for i, o := range w.on {
			if w.pick && o.index == g.picks[w.at] {
				b.point = o.point
			}
			b.ways = append(b.ways, chance{o.kind, o.own, i, o.loop})
		}
		return []blocked{b}
	}
	s := g.sums[w.call.fn]
	if s == nil {
		return nil
	}
	for _, k := range slices.SortedFunc(maps.Keys(s.waits), compareAwaits) {
		p, ok := w.call.point(k.point)
		if !ok {
			continue
		}
		b := blocked{point: p, at: s.waits[k].at, via: w.call.fn}
		for _, x := range append(readChances(k.also), chance{kind: k.kind, own: k.of}) {
			if n, _ := fmt.Sscanf(x.own, "param %d", &x.i); n == 1 && k.kind != forLock {
				x.own = w.call.own[x.i]
				b.ways = append(b.ways, x)
			}
		}
		out = append(out, b)
	}
	return out
}

// also writes down those ways that callers know, and readChances reads that.
func (b blocked) also() string {
	var out []string
	for _, w := range b.ways {
		if strings.HasPrefix(w.own, "param ") {
			out = append(out, fmt.Sprint(w.kind, " ", w.loop, " ", w.own))
		}
	}
	slices.Sort(out)
	return strings.Join(slices.Compact(out), ",")
}

func readChances(also string) (out []chance) {
	if also == "" {
		return nil
	}
	for _, s := range strings.Split(also, ",") {
		f := strings.SplitN(s, " ", 3)
		out = append(out, chance{kind: f[0], loop: f[1] == "true", own: f[2]})
	}
	return out
}

func compareAwaits(a, b await) int {
	return cmp.Or(comparePoints(a.point, b.point), strings.Compare(a.also, b.also))
}

// meets reports whether b is at one end of a channel while others wait for owes at the
// other end. Then neither is stuck. is tells whether a chance is about that channel.
func (b blocked) meets(owes string, is func(chance) bool) bool {
	return slices.ContainsFunc(b.ways, func(x chance) bool {
		// A loop that sends every round makes those happy who want a value, but not those who
		// wait until there are no more.
		return opposite(owes, x.kind) && !(owes == forShut && x.loop) && is(x)
	})
}

func (g *graph) wait(w *wait) {
	if w.call == nil && len(w.on) == 0 {
		g.needs = append(g.needs, need{point: point{forClose, unknownChan}, at: w.at, who: w.who})
		return
	}
	for _, b := range g.blocked(w) {
		n := need{point: g.at(b.point), at: w.at, who: w.who, via: b.via, also: b.also(), while: w.stillDoes(), stays: !w.main}
		g.needs = append(g.needs, n)
		if w.main {
			g.waits = append(g.waits, n)
		}
		if w.group != "" {
			g.step(step{from: point{forGroup, w.group}, to: b.point, at: b.at, who: w.whoIn(b)})
		}
		for i, o := range w.owes {
			// To receive until it's closed is only a duty if somebody counts on it.
			if g.sure(o.unless) || o.cand > 0 && !g.drains(o.by, o.cand-1) {
				continue
			}
			kinds := []string{o.kind}
			if o.kind == forClose { // whoever has to close it does that for both
				kinds = append(kinds, forShut)
			}
			for _, kind := range kinds {
				if b.meets(kind, func(x chance) bool { return x.i < len(o.same) && o.same[x.i] }) {
					continue
				}
				to := b.point
				if o.in != nil {
					to = point{forGroup, fmt.Sprint(b.of, " at ", w.at, " for ", w.run, " ", i, " ", kind)}
					g.members(w, o, kind, to)
				}
				g.step(step{from: point{kind, o.of}, to: to, at: b.at, who: w.whoIn(b)})
			}
		}
	}
	if w.call == nil || g.sums[w.call.fn] == nil {
		return
	}
	s := g.sums[w.call.fn]
	for _, k := range slices.SortedFunc(maps.Keys(s.steps), comparePairs) {
		a, ok := w.call.point(k[0])
		b, ok2 := w.call.point(k[1])
		if ok && ok2 {
			old := s.steps[k]
			old.from, old.to = a, b
			g.step(old)
		}
	}
	for _, k := range slices.SortedFunc(maps.Keys(s.needs), comparePoints) {
		if p, ok := w.call.point(k); ok {
			n := need{point: g.at(p), at: w.at, who: w.who, via: w.call.fn, stays: s.needs[k].stays || !w.main}
			if !s.needs[k].stays {
				n.while = w.stillDoes()
			}
			g.needs = append(g.needs, n)
		}
	}
	for _, u := range s.undone {
		if of := w.call.name(u.of); of != "" {
			u.of = g.root(of)
			g.undone = append(g.undone, u)
		}
	}
	for of := range s.tight {
		if of = w.call.name(of); of != "" {
			g.tight[g.root(of)] = true
		}
	}
}

func (w *wait) whoIn(b blocked) string {
	if b.via != "" {
		return w.who + ", in " + b.via + ","
	}
	return w.who
}

// members adds what the goroutines of a WaitGroup wait for, while w waits for them, and
// others wait for w to do o. If one of them wants something from a channel, then none of
// the goroutines is stuck if it could also send on that. So those are left out.
func (g *graph) members(w *wait, o owe, kind string, group point) {
	for _, m := range g.log.waits {
		if _, started := o.in[m.run]; m.group != w.on[0].of || !started {
			continue
		}
		for _, b := range g.blocked(m) {
			if !b.meets(kind, func(x chance) bool { return slices.Contains(o.in[m.run], x.own) }) {
				g.step(step{from: group, to: b.point, at: b.at, who: m.whoIn(b)})
			}
		}
	}
}

// opposite reports whether waiting for one end of a channel means that nobody can be stuck
// at the other one.
func opposite(owes, waits string) bool {
	return owes == forDrain && receives(waits) || receives(owes) && waits == forRoom
}

func receives(kind string) bool { return kind == forValue || kind == forClose || kind == forShut }

// connect adds what is true of every channel.
func (g *graph) connect() {
	seen := map[string]bool{}
	for k := range g.steps {
		seen[k[1].of], seen[k[0].of] = true, true
	}
	for _, n := range g.needs {
		seen[n.of] = true
	}
	for _, of := range slices.Sorted(maps.Keys(seen)) {
		// It can only be closed after all is sent.
		g.step(step{from: point{forClose, of}, to: point{forValue, of}})
		g.step(step{from: point{forShut, of}, to: point{forValue, of}})
		if g.tight[of] {
			g.step(step{from: point{forRoom, of}, to: point{forDrain, of}})
		}
	}
}

// summary keeps what callers can see.
func (g *graph) summary() *summary {
	s := &summary{map[[2]point]step{}, map[point]need{}, map[await]need{}, map[[2]string]undone{}, map[string]bool{}, map[[2]string]bool{}}
	members := map[string][]string{}
	names := map[string]bool{}
	for a, b := range g.up {
		names[a], names[b] = true, true
	}
	add := func(p point) { names[p.of] = true }
	for k := range g.steps {
		add(k[0])
		add(k[1])
	}
	for _, n := range g.needs {
		add(n.point)
	}
	for _, u := range g.undone {
		names[u.of] = true
	}
	for of := range g.tight {
		names[of] = true
	}
	for _, n := range slices.Sorted(maps.Keys(names)) {
		if visible(n) {
			members[g.root(n)] = append(members[g.root(n)], n)
		}
	}
	seen := func(p point) (out []point) {
		if p.kind == forLock {
			return []point{p}
		} else if p.kind == forGroup {
			return nil
		}
		for _, n := range members[p.of] {
			out = append(out, point{p.kind, n})
		}
		return out
	}
	next := g.next()
	starts := map[point]bool{}
	for k := range g.steps {
		starts[k[0]] = true
	}
	for from := range starts {
		froms := seen(from)
		if len(froms) == 0 {
			continue
		}
		g.reach(from, next, func(to point, path []step) {
			for _, a := range froms {
				for _, b := range seen(to) {
					first := path[0]
					for _, p := range path { // the first one that says something
						if first = p; p.who != "" {
							break
						}
					}
					first.from, first.to = a, b
					if len(path) > 1 && first.path == nil {
						first.path = path
					}
					s.steps[[2]point{a, b}] = first
				}
			}
		})
	}
	for _, n := range g.needs {
		for _, p := range seen(n.point) {
			if old, ok := s.needs[p]; !ok || n.stays && !old.stays {
				n := n
				n.point = p
				s.needs[p] = n
			}
		}
	}
	for _, n := range g.waits {
		put := func(p point) {
			if _, ok := s.waits[await{p, n.also}]; !ok {
				n := n
				n.point = p
				s.waits[await{p, n.also}] = n
			}
		}
		for _, p := range seen(n.point) {
			put(p)
		}
		g.reach(n.point, next, func(to point, _ []step) {
			for _, p := range seen(to) {
				put(p)
			}
		})
	}
	for _, u := range g.undone {
		for _, n := range members[u.of] {
			if _, ok := s.undone[[2]string{n, u.what}]; !ok {
				u := u
				u.of, u.unless, u.after = n, nil, nil
				s.undone[[2]string{n, u.what}] = u
			}
		}
	}
	for of, list := range members {
		for i, n := range list {
			if g.tight[of] {
				s.tight[n] = true
			}
			if i > 0 {
				s.same[[2]string{list[0], n}] = true
			}
		}
		if of == g.root(unknownChan) {
			for _, n := range list {
				s.undone[[2]string{n, notKnown}] = undone{n, notKnown, 0, g.log.name, nil, nil}
			}
		}
	}
	return s
}

func (g *graph) next() map[point][]step {
	out := map[point][]step{}
	for _, k := range slices.SortedFunc(maps.Keys(g.steps), comparePairs) {
		out[k[0]] = append(out[k[0]], g.steps[k])
	}
	return out
}

// reach calls found for all that from leads to, nearest first, with the way there.
func (g *graph) reach(from point, next map[point][]step, found func(point, []step)) {
	came := map[point]step{}
	for todo := []point{from}; len(todo) > 0; todo = todo[1:] {
		for _, s := range next[todo[0]] {
			if _, ok := came[s.to]; ok {
				continue
			}
			came[s.to] = s
			var path []step
			for at := s.to; ; {
				path = append(path, came[at])
				if at = came[at].from; at == from {
					break
				}
			}
			slices.Reverse(path)
			found(s.to, path)
			todo = append(todo, s.to)
		}
	}
}

// gets reports whether what w waits for may be a func that sends on ch, or closes it.
func (w *wait) gets(c Ctx, ch Value) bool {
	if w.call == nil {
		return slices.ContainsFunc(w.on, func(o option) bool { return o.point == anyFunc })
	}
	return slices.ContainsFunc(w.call.vals, func(v Value) bool { return v != nil && equal(c.level(), v, ch) }) ||
		!slices.ContainsFunc(w.call.left, func(m cell) bool { return isOpen(m.Type) && equal(c.level(), m.Ptr, ch) })
}

// stillDoes lists the channels that somebody who waits surely has to send on, or to close.
func (w *wait) stillDoes() (out []string) {
	for _, o := range w.owes {
		if o.sure {
			out = append(out, o.kind+" "+o.of)
		}
	}
	return out
}

// emptied lists the channels from which all values have been received, and which are closed.
func (c Ctx) emptied(held []cell) (out []string) {
	for _, n := range c.Chans {
		if c.isDrained(n.ch) {
			out = append(out, forClose+" "+n.name, forValue+" "+n.name)
		}
	}
	for _, m := range held {
		if isComing(m.Type) && c.proves(prim("==", m.Val, VLit{int64(0)})) {
			out = append(out, forValue+" "+c.nameOf(m.Ptr.(VPrim).Args[0]))
		}
	}
	return out
}

// later reports whether u is only left undone after n is over. That is so if whoever leaves it
// has received all from a channel on which whoever waits has yet to send. A quit channel does
// that, and so does one that says that a goroutine is done.
//
// A name can stand for another channel in each round of a loop. So this only goes for one that
// was made outside of all loops.
func (g *graph) later(u undone, n need) bool {
	return slices.ContainsFunc(u.after, func(a string) bool {
		_, of, _ := strings.Cut(a, " ")
		return slices.Contains(n.while, a) && g.isOne(of)
	})
}

// isOne reports whether a name stands for a single channel while the func runs.
func (g *graph) isOne(name string) bool {
	if strings.HasPrefix(name, "param ") {
		return true
	}
	var at token.Pos
	if n, _ := fmt.Sscanf(name, "@%d", &at); n == 0 {
		if n, _ = fmt.Sscanf(name, "%d/", &at); n == 0 {
			return false
		}
	}
	d := g.Globals[g.log.name]
	if d == nil || d.Decl == nil || d.Decl.Body == nil {
		return false
	}
	one := true
	visit(d.Decl.Body, func(n any) {
		switch n := n.(type) {
		case *For:
			one = one && !(n.At <= at && at <= n.Body.End)
		case *FuncLit:
			one = one && !(n.Pos() <= at && at <= n.Body.End)
		}
	})
	return one
}

// ---- What is wrong

// problem gives the first one, and notes in wrong where all of them are.
func (g *graph) problem() (first *Error) {
	for _, n := range g.needs {
		for _, u := range append(slices.Clone(g.undone), undone{of: g.root(unknownChan), what: notKnown}) {
			if u.of != n.of || n.kind == forLock || n.kind == forGroup || g.later(u, n) {
				continue
			}
			bad := false
			switch n.kind {
			case forValue:
				bad = u.what == notAllSent || u.what == putAway || u.what == notKnown
			case forClose:
				bad = u.what != notDrained && u.what != notShut
			case forShut:
				bad = u.what != notDrained
			case forRoom:
				bad = u.what == notAllSent || g.tight[n.of] && (u.what == notDrained || u.what == notKnown)
			case forDrain:
				bad = u.what == notDrained || u.what == notKnown
			}
			if bad {
				g.wrong[n.at] = true
				if first == nil {
					first = g.nobody(n, u)
				}
			}
		}
	}
	if first != nil {
		return first
	}
	next := g.next()
	var best []step
	for _, from := range slices.SortedFunc(maps.Keys(next), comparePoints) {
		g.reach(from, next, func(to point, path []step) {
			if to == from && (best == nil || len(path) < len(best)) {
				best = path
			}
		})
	}
	if best == nil {
		return nil
	}
	// Start with something that is in this func, if there is any.
	for i, s := range best {
		if s.who != "" && !strings.Contains(s.who, ", in ") {
			best = append(slices.Clone(best[i:]), best[:i]...)
			break
		}
	}
	at := token.NoPos
	text := "possible deadlock: these can all wait for each other"
	said := map[string]bool{}
	for _, s := range best {
		if s.who == "" {
			continue
		}
		if at == token.NoPos {
			at = s.at
		}
		line := fmt.Sprintf("\n    %s %s, but may be waiting%s %s", s.who, g.duty(s.from), g.onLine(s.at), g.waiting(s.to))
		if !said[line] {
			text += line
		}
		said[line] = true
	}
	if !g.wrong[at] {
		g.wrong[at] = false
	}
	return &Error{at, text + g.advice(best)}
}

func (g *graph) onLine(at token.Pos) string { return Ctx{Checker: g.Checker}.onLine(at) }

func (g *graph) display(of string) string {
	if of == g.root(unknownChan) {
		return "a channel"
	}
	if s := g.log.show[of]; s != "" {
		return s
	}
	return "a channel"
}

func (g *graph) duty(p point) string {
	switch p.kind {
	case forValue:
		return "still has to send on " + g.display(p.of)
	case forClose, forShut:
		if g.isEnder(p.of) {
			return "has to end " + g.display(p.of)
		}
		return "has to close " + g.display(p.of)
	case forRoom, forDrain:
		return "has to receive from " + g.display(p.of)
	case forLock:
		if p == anyFunc {
			return "may run when a func value is called"
		}
		return "has a " + p.of + " locked"
	}
	return "has to end"
}

func (g *graph) waiting(p point) string {
	switch p.kind {
	case forValue, forClose, forShut:
		if g.isEnder(p.of) {
			return "for the end of " + g.display(p.of)
		}
		return "for something from " + g.display(p.of)
	case forRoom, forDrain:
		return "for somebody to receive from " + g.display(p.of)
	case forLock:
		if p == anyFunc {
			return "for a func value that it calls"
		}
		return "to lock a " + p.of
	}
	return "for goroutines to end"
}

func (g *graph) advice(circle []step) string {
	locks := map[string]bool{}
	for _, s := range circle {
		if s.from.kind != forLock || s.to.kind != forLock {
			return ""
		}
		if s.from == anyFunc {
			return "\n    unlock it before calling the func"
		}
		locks[s.from.of] = true
	}
	if len(locks) == 1 {
		return "\n    if another goroutine locks the same two the other way around, both hang. Unlock the first one before locking the second"
	}
	return "\n    always lock them in the same order"
}

func (g *graph) nobody(n need, u undone) *Error {
	name := g.display(n.of)
	in := ""
	if n.via != "" {
		in = n.via + ", called here, "
	}
	verb := map[bool]string{true: "waits", false: "this waits"}[in != ""]
	text := "possible deadlock: " + in + verb
	where := u.who + " ends" + g.onLine(u.at)
	if receives(n.kind) && g.isEnder(n.of) {
		text += " for the end of " + name + ", and that may never come\n    "
		switch u.what {
		case notClosed:
			text += where + " without calling the cancel func that it had. Call it on every way out, for example with  defer cancel()"
		case putAway:
			text += fmt.Sprintf("%s puts its cancel func in a struct%s, and nothing says that anybody calls it", u.who, g.onLine(u.at))
		default:
			text += "nothing says who surely ends it. If it has a cancel func, call that on every way out, and before you wait for others that need it. If it comes from a trusted func, that one could say  ensures ends(result)"
		}
		return &Error{n.at, text}
	}
	if receives(n.kind) {
		text += " for something from " + name + ", and that may never come\n    "
		switch u.what {
		case notClosed:
			text += fmt.Sprintf("%s without close(%s). Close it, or say how many come, right after it's made: promise owed(%s) == n", where, name, name)
		case notAllSent:
			text += fmt.Sprintf("%s, and maybe %s hasn't got exactly as many as were promised by then", where, name)
		case putAway:
			text += fmt.Sprintf("%s puts the right to close it in a struct%s, and nothing says that anybody uses it", u.who, g.onLine(u.at))
		case notShut:
			text += "it gives values, but nothing says that it's ever closed. If it is, " + u.who + " could say  ensures ends(result)"
		case notMore:
			text += u.who + " only says that as many come as its ensures has in coming(result), and nothing says that it's ever closed"
		default:
			text += "nothing says who sends on it or closes it. For a channel from a trusted func, that is  ensures arrives(result)"
		}
		return &Error{n.at, text}
	}
	text += " until somebody receives from " + name + ", and maybe nobody does\n    "
	switch u.what {
	case notDrained:
		giveUp := ""
		if len(g.log.ends) > 0 {
			giveUp = ". Or let the sender give up when a context ends, with a select, and call the cancel func of that on every way out"
		}
		short := text
		text += fmt.Sprintf("%s, and may leave something in %s by then. Receive until it's closed, as in  for range %s { }  or start a goroutine that surely does", where, name, name)
		for _, k := range u.unless {
			if k.maybe.IsValid() {
				return &Error{n.at, short + fmt.Sprintf("%s. The goroutine started%s would receive all, but maybe none is. Say that at least one is, as in  requires 1 <= workers", where, g.onLine(k.maybe)) + giveUp}
			}
			if k.fn != "" {
				return &Error{n.at, short + fmt.Sprintf("%s, and gave %s to %s, which doesn't surely receive until it's closed", where, name, k.fn) + giveUp}
			}
		}
		if g.tight[n.of] && !strings.Contains(name, " ") {
			text += fmt.Sprintf(". Or give it room for the most that are ever sent, as in  make(chan T, 1).  If the checker can't count them, because of a loop or another func, add  promise owed(%s) == n", name)
		}
		text += giveUp
	case notAllSent:
		text += fmt.Sprintf("%s, and maybe %s hasn't got exactly as many as were promised by then", where, name)
	default:
		text += "nothing says who receives from it"
	}
	return &Error{n.at, text}
}
