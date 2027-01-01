package main

// smt.go: writes what is known as a question for Z3. Together with Z3 itself, this is what has to be
// right for an answer to be right.
//
// Z3 knows three things here: that equal arguments give equal results, how whole numbers add up and
// compare, and how to go through all cases. The rest is said in words that it knows:
//
//   - An int is a whole number from -half to half-1. A sum is the whole number that you'd expect, minus
//     some multiple of 2*half that brings it back into that range. So it wraps around as in Go.
//   - Everything else is something unknown, in one set U. An operation such as len or xs[i] is an
//     unknown function, and there is a line for each thing that is known about it.
//   - every(xs, f) isn't a question about all i for Z3. Each index and each key that comes up is tried
//     here, and to prove an every, there is one more that nothing is known about. That way Z3 never
//     has to guess, and it soon finds an answer, also if that is no.
//
// Leaving something out is safe: then less can be proved. Saying too much is not.

import (
	"cmp"
	"fmt"
	"math/big"
	"reflect"
	"slices"
	"strconv"
	"strings"
)

// smtNode is an expression that has got a name. The same expression always gets the same one.
type smtNode struct {
	name string
	sort byte // 'U', 'I' for a whole number, 'B' for a condition or 'R' for a real number
}

func (n smtNode) String() string { return n.name }

var sortNames = map[byte]string{'U': "U", 'I': "Int", 'B': "Bool", 'R': "Real"}

var (
	yes     = smtNode{"true", 'B'}
	no      = smtNode{"false", 'B'}
	nowhere = smtNode{} // instead of a condition: inside of a func, where nothing can be said about it
)

// polarity says what is asked about a condition: what follows if it's true, or if it's false.
type polarity int

const (
	ifTrue polarity = 1 << iota
	ifFalse
)

func (p polarity) not() polarity { return p>>1 | p&1<<1 }

type smtKey struct { // an index or a key that comes up
	v      Value
	ty     string  // the name of its type
	as     smtNode // in U, or a number for an index
	rounds int
}

type smtEach struct { // something that says something about each key
	v      VPrim
	ty     string // of its keys
	as     smtNode
	rounds int
	done   int // how many keys it has met
}

type question struct {
	level int
	bits  uint
	half  *big.Int
	wraps bool // whether the size of an int matters, other than as a limit
	wrong bool // something and its opposite are both claimed

	head, body strings.Builder // declarations and definitions, and what is claimed
	nodes      map[string]smtNode
	claimed    map[string]bool
	opposite   map[smtNode]smtNode
	halves     map[smtNode][2]smtNode // of a && b
	asked      map[smtNode][]smtNode  // the keys that are looked up in a map
	maps       []smtNode              // and those maps, in order
	outer      map[smtNode]smtNode    // the place around a place

	keys    []smtKey
	eachs   []*smtEach
	texts   []VPrim             // strings that were put together
	strings []VLit              // and those that are constants
	consts  map[string][]string // the names of different constants, by kind
	cons    map[*Data]bool      // the structs that are put together somewhere
	parts   []structPart        // and those that are taken apart
	alike   map[smtNode]bool    // the values of which something asks whether they are the same
	odd     []oddValue
	places  map[any]int
	rounds  int // how many rounds of trying keys led here
	loops   int
	indexed bool
}

type structPart struct {
	d      *Data
	params []Value
	x      Value
}

type oddValue struct {
	v  Value
	as smtNode
}

const (
	mostRounds = 3    // of trying keys that only come up because of others
	mostKeys   = 80   // and how many of them
	mostTries  = 2000 // and how often
)

// contradict reports whether the facts can't all be true, for ints with this many bits.
func contradict(level int, facts []Fact, bits uint) bool {
	no, _ := contradictory(level, facts, bits)
	return no
}

// contradictory also tells whether the size of an int matters. If it doesn't, then what is impossible
// for large ints is for small ones.
func contradictory(level int, facts []Fact, bits uint) (no, wraps bool) {
	q := &question{level: level, bits: bits, half: new(big.Int).Lsh(big.NewInt(1), bits-1),
		nodes: map[string]smtNode{}, claimed: map[string]bool{}, opposite: map[smtNode]smtNode{}, halves: map[smtNode][2]smtNode{}, outer: map[smtNode]smtNode{}, asked: map[smtNode][]smtNode{},
		consts: map[string][]string{}, cons: map[*Data]bool{}, alike: map[smtNode]bool{}, places: map[any]int{}}
	q.head.WriteString("(declare-sort U 0)\n(declare-fun mk (Int) U)\n(declare-fun n (U) Int)\n(declare-const T U)\n(declare-const F U)\n(declare-const nil U)\n")
	q.body.WriteString("(assert (not (= T F)))\n")
	for _, f := range facts {
		is := ifTrue
		if !f.Is {
			is = ifFalse
		}
		v := q.cond(f.V, yes, is)
		if !f.Is {
			v = q.not(v)
		}
		q.claim(v)
	}
	if q.wrong {
		return true, q.wraps
	}
	q.finish()
	return z3.contradicts(q.head.String() + q.body.String()), q.wraps
}

// ---- Expressions

func (q *question) claim(v smtNode) {
	if v == yes || v == nowhere || q.claimed[v.name] {
		return
	}
	if both, ok := q.halves[v]; ok {
		q.claim(both[0])
		q.claim(both[1])
		return
	}
	q.claimed[v.name] = true
	if b, ok := q.opposite[v]; ok && q.claimed[b.name] || v == no { // there's no need to ask Z3
		q.wrong = true
	}
	q.body.WriteString("(assert " + v.name + ")\n")
}

// say claims something that is written out.
func (q *question) say(format string, args ...any) { q.claim(q.def('B', format, args...)) }

// def gives an expression a name.
func (q *question) def(sort byte, format string, args ...any) smtNode {
	return q.named(sort, fmt.Sprintf(format, args...))
}

// named is def for a text that is written out already.
func (q *question) named(sort byte, text string) smtNode {
	if n, ok := q.nodes[text]; ok {
		return n
	}
	n := smtNode{"e" + strconv.Itoa(len(q.nodes)), sort}
	q.nodes[text] = n
	q.head.WriteString("(define-fun " + n.name + " () " + sortNames[sort] + " " + text + ")\n")
	return n
}

// constant declares something unknown. what has to say all that makes it different from others.
func (q *question) constant(sort byte, what string) smtNode {
	what = "const " + what
	if n, ok := q.nodes[what]; ok {
		return n
	}
	n := smtNode{fmt.Sprintf("c%d", len(q.nodes)), sort}
	q.nodes[what] = n
	fmt.Fprintf(&q.head, "(declare-const %s %s)\n", n.name, sortNames[sort])
	return n
}

// call applies an unknown function to arguments.
func (q *question) call(sort byte, fn string, args ...smtNode) smtNode {
	if len(args) == 0 {
		return q.constant(sort, "f "+fn)
	}
	in := make([]byte, 0, 64)
	size := 0
	for _, a := range args {
		in = append(in, a.sort)
		size += 1 + len(a.name)
	}
	key := "fn " + string(in) + " " + string(sort) + " " + fn
	f, ok := q.nodes[key]
	if !ok {
		f = smtNode{fmt.Sprintf("f%d", len(q.nodes)), sort}
		q.nodes[key] = f
		var sorts []string
		for _, a := range args {
			sorts = append(sorts, sortNames[a.sort])
		}
		fmt.Fprintf(&q.head, "(declare-fun %s (%s) %s)\n", f.name, strings.Join(sorts, " "), sortNames[sort])
	}
	text := make([]byte, 0, size+len(f.name)+2)
	text = append(append(text, '('), f.name...)
	for _, a := range args {
		text = append(append(text, ' '), a.name...)
	}
	return q.named(sort, string(append(text, ')')))
}

func (q *question) not(a smtNode) smtNode {
	switch a {
	case yes:
		return no
	case no:
		return yes
	}
	if b, ok := q.opposite[a]; ok {
		return b
	}
	b := smtNode{"(not " + a.name + ")", 'B'}
	q.opposite[a], q.opposite[b] = b, a
	return b
}

func (q *question) and(a, b smtNode) smtNode {
	switch {
	case a == no || b == no:
		return no
	case a == yes || a == b:
		return b
	case b == yes:
		return a
	}
	c := q.named('B', "(and "+a.name+" "+b.name+")")
	q.halves[c] = [2]smtNode{a, b}
	return c
}

func (q *question) or(a, b smtNode) smtNode { return q.not(q.and(q.not(a), q.not(b))) }

func (q *question) implies(a, b smtNode) smtNode {
	switch {
	case a == yes:
		return b
	case a == no || b == yes:
		return yes
	}
	return q.named('B', "(=> "+a.name+" "+b.name+")")
}

func (q *question) same(a, b smtNode) smtNode {
	if a == b {
		return yes
	}
	if a.name > b.name {
		a, b = b, a
	}
	return q.named('B', "(= "+a.name+" "+b.name+")")
}

func (q *question) pick(c, a, b smtNode) smtNode {
	switch {
	case c == yes || a == b:
		return a
	case c == no:
		return b
	}
	return q.named(a.sort, "(ite "+c.name+" "+a.name+" "+b.name+")")
}

// under is where and what, unless nothing can be said there.
func (q *question) under(where, c smtNode) smtNode {
	if where == nowhere {
		return nowhere
	}
	in := q.and(where, c)
	if in != where && in != yes && in != no {
		q.outer[in] = where
	}
	return in
}

func number(n *big.Int) string {
	if n.Sign() < 0 {
		return "(- " + new(big.Int).Neg(n).String() + ")"
	}
	return n.String()
}

func (q *question) num(n *big.Int) smtNode { return smtNode{number(n), 'I'} }

// place numbers things that have no name of their own.
func (q *question) place(x any) int {
	n, ok := q.places[x]
	if !ok {
		n = len(q.places)
		q.places[x] = n
	}
	return n
}

// ---- Conditions

// cond writes a bool as a condition. where is what has to be true for v to mean anything: under a
// condition that is false, xs[i] may not be there at all.
func (q *question) cond(v Value, where smtNode, is polarity) smtNode {
	switch v := v.(type) {
	case VLit:
		if v.V.(bool) {
			return yes
		}
		return no
	case VIf:
		t, tok := v.Then.(VLit)
		e, eok := v.Else.(VLit)
		switch {
		case tok && eok && t.V == false && e.V == true:
			return q.not(q.cond(v.Cond, where, is.not()))
		case eok && e.V == false: // a && b
			a := q.cond(v.Cond, where, is)
			return q.and(a, q.cond(v.Then, q.under(where, a), is))
		case tok && t.V == true: // a || b
			a := q.cond(v.Cond, where, is)
			return q.or(a, q.cond(v.Else, q.under(where, q.not(a)), is))
		case tok && t.V == false: // !a && b
			a := q.cond(v.Cond, where, is.not())
			return q.and(q.not(a), q.cond(v.Else, q.under(where, q.not(a)), is))
		case eok && e.V == true: // !a || b
			a := q.cond(v.Cond, where, is.not())
			return q.implies(a, q.cond(v.Then, q.under(where, a), is))
		}
		c := q.cond(v.Cond, where, ifTrue|ifFalse)
		return q.pick(c, q.cond(v.Then, q.under(where, c), is), q.cond(v.Else, q.under(where, q.not(c)), is))
	case VPrim:
		if c, ok := q.compare(v, where, is); ok {
			return c
		}
	}
	x := q.value(v, where)
	q.say("(or (= %s T) (= %s F))", x, x)
	return q.def('B', "(= %s T)", x)
}

// isCond reports whether compare knows an operation.
func isCond(op string) bool {
	switch op {
	case "<", "<=", "==", "u<", "u<=", "same", "alike", "every", "has", "made", "f<", "f<=", "f==":
		return true
	}
	return false
}

func (q *question) compare(v VPrim, where smtNode, is polarity) (smtNode, bool) {
	if !isCond(v.Op) {
		return no, false
	}
	switch v.Op {
	case "<", "<=", "==":
		x, y := q.number(v.Args[0], where), q.number(v.Args[1], where)
		if v.Op == "==" {
			return q.same(x, y), true
		}
		return q.def('B', "(%s %s %s)", v.Op, x, y), true
	case "u<", "u<=":
		return q.cond(unsigned(v), where, is), true
	case "f<", "f<=", "f==":
		// Those that are numbers have a place among the real numbers, which keeps their order. An
		// infinity has one too, above all others.
		x, y := q.value(v.Args[0], where), q.value(v.Args[1], where)
		rx, ry := q.call('R', "real", x), q.call('R', "real", y)
		c := q.same(rx, ry)
		if v.Op != "f==" {
			c = q.def('B', "(%s %s %s)", v.Op[1:], rx, ry)
		}
		return q.and(q.and(q.call('B', "is a number", x), q.call('B', "is a number", y)), c), true
	case "has":
		m, k := q.value(v.Args[0], where), q.value(v.Args[1], where)
		q.key(v.Args[1], v.Args[2], k)
		c := q.has(m, k)
		q.claim(q.implies(c, q.made(m)))
		q.say("(=> %s (< 0 %s))", c, q.length(m))
		return c, true
	case "made":
		return q.made(q.value(v.Args[0], where)), true
	}
	x, y := q.value(v.Args[0], where), q.value(v.Args[1], where)
	switch v.Op {
	case "every":
		c := q.call('B', "every", x, y)
		if is&ifTrue != 0 {
			q.each(v, v.Args[2], c)
		}
		if is&ifFalse != 0 { // it's wrong for some key
			q.unless(c, func() Value { return instance(v, q.some(v.Args[2])) })
		}
		return c, true
	case "alike":
		c := q.same(x, y)
		if is&ifFalse != 0 {
			q.unless(c, func() Value { return agree(v, q.some(v.Args[2])) })
		}
		return c, true
	}
	c := q.same(x, y)
	if len(v.Args) == 3 && is&ifFalse != 0 && c != yes { // slices
		q.unless(c, func() Value { return negate(differ(v, q.some(vInt))) })
	}
	if is&ifFalse != 0 && c != yes { // if they're structs, then that's about their fields, see finish
		q.alike[x], q.alike[y] = true, true
	}
	for i, a := range v.Args[:2] {
		if con, ok := a.(VCon); ok && con.C.D.Struct {
			q.parts = append(q.parts, structPart{con.C.D, con.Params, v.Args[1-i]})
		}
	}
	return c, true
}

// unless says that v is false if c is. It says so once.
func (q *question) unless(c smtNode, v func() Value) {
	if q.once("unless " + c.name) {
		q.claim(q.or(c, q.not(q.cond(v(), q.not(c), ifFalse))))
	}
}

func (q *question) once(what string) bool {
	if q.claimed[what] {
		return false
	}
	q.claimed[what] = true
	return true
}

// some makes up a key.
func (q *question) some(ty Value) Value {
	k := VVar{q.level, someKey}
	q.level++
	if equal(q.level, ty, vInt) {
		q.key(k, ty, q.number(k, yes))
	} else {
		q.key(k, ty, q.value(k, yes))
	}
	return k
}

// has says that m has the key k, and remembers that somebody asked.
func (q *question) has(m, k smtNode) smtNode {
	c := q.call('B', "has", m, k)
	if q.once("has " + c.name) {
		if q.asked[m] == nil {
			q.maps = append(q.maps, m)
		}
		q.asked[m] = append(q.asked[m], k)
	}
	return c
}

// count says that a map with two different keys has a length of at least 2.
func (q *question) count() {
	for _, m := range q.maps {
		ks := q.asked[m][:min(len(q.asked[m]), 12)]
		for i, k := range ks {
			for _, j := range ks[:i] {
				both := q.and(q.has(m, j), q.has(m, k))
				q.claim(q.implies(both, q.or(q.same(j, k), q.def('B', "(< 1 %s)", q.plainLength(m)))))
			}
		}
	}
}

func (q *question) made(m smtNode) smtNode {
	c := q.call('B', "made", m)
	q.claim(q.or(c, q.same(q.length(m), smtNode{"0", 'I'})))
	return c
}

func (q *question) length(xs smtNode) smtNode {
	n := q.call('I', "len", xs)
	q.say("(and (<= 0 %s) (< %s %s))", n, n, number(q.half))
	return n
}

// ---- Numbers

// total is a sum of unknown numbers, each times something, plus a constant.
type total struct {
	times map[string]*big.Int
	plus  *big.Int
}

// add adds v, times k, to l. It doesn't look at wrapping, so l is only right up to a multiple of 2*half.
func (q *question) add(l *total, v Value, k *big.Int, where smtNode) {
	switch v := v.(type) {
	case VLit:
		l.plus.Add(l.plus, new(big.Int).Mul(k, big.NewInt(v.V.(int64))))
		return
	case VPrim:
		if v.Op == "+" || v.Op == "-" {
			q.add(l, v.Args[0], k, where)
			if v.Op == "-" {
				k = new(big.Int).Neg(k)
			}
			q.add(l, v.Args[1], k, where)
			return
		}
		if x, n, ok := multiple(v); ok {
			q.add(l, x, new(big.Int).Mul(k, big.NewInt(n)), where)
			return
		}
	}
	x := q.number(v, where).name
	if l.times[x] == nil {
		l.times[x] = new(big.Int)
	}
	if l.times[x].Add(l.times[x], k); l.times[x].Sign() == 0 {
		delete(l.times, x)
	}
}

// multiple recognises k * x and x * k, where k is a constant.
func multiple(p VPrim) (x Value, k int64, ok bool) {
	if p.Op != "*" || len(p.Args) != 2 {
		return nil, 0, false
	}
	for i, a := range p.Args {
		if l, ok := a.(VLit); ok {
			return p.Args[1-i], l.V.(int64), true
		}
	}
	return nil, 0, false
}

// around brings l into the range from low up to low+size-1, by taking away a multiple of size.
func (q *question) around(l *total, low, size *big.Int) smtNode {
	inside := func(n *big.Int) *big.Int { // for a constant
		n = new(big.Int).Sub(n, low)
		return n.Add(n.Mod(n, size), low)
	}
	if len(l.times) == 0 {
		q.wraps = q.wraps || inside(l.plus).Cmp(l.plus) != 0 || l.plus.CmpAbs(big.NewInt(1<<30)) > 0
		return q.num(inside(l.plus))
	}
	var names []string
	most := new(big.Int) // how far from l.plus the sum can be
	for x, k := range l.times {
		names = append(names, x)
		most.Add(most, new(big.Int).Abs(k))
	}
	slices.Sort(names)
	most.Mul(most, q.half)
	full := low.Cmp(new(big.Int).Neg(q.half)) == 0 && size.Cmp(new(big.Int).Lsh(q.half, 1)) == 0
	plus := inside(l.plus)
	if full && len(names) == 1 && plus.Sign() == 0 && l.times[names[0]].Cmp(big.NewInt(1)) == 0 {
		return smtNode{names[0], 'I'} // it's in this range already
	}
	var sum strings.Builder
	for _, x := range names {
		if k := l.times[x]; k.Cmp(big.NewInt(1)) == 0 {
			sum.WriteString(" " + x)
		} else {
			fmt.Fprintf(&sum, " (* %s %s)", number(k), x)
		}
	}
	text := fmt.Sprintf("%s + %s from %s size %s", sum.String(), plus, low, size)
	r := q.constant('I', text)
	if !q.once("around " + text) {
		return r
	}
	q.wraps = true
	times := q.constant('I', "times "+text)
	// The multiple can't be more than what the sum can be off by.
	first, last := new(big.Int).Sub(plus, most), new(big.Int).Add(plus, most)
	first.Div(first.Sub(first, low), size)
	last.Div(last.Sub(last, low), size)
	if plus.Sign() != 0 || len(names) == 1 {
		sum.WriteString(" " + number(plus))
	}
	q.say("(= %s (- (+%s) (* %s %s)))", r, sum.String(), size, times)
	q.say("(and (<= %s %s) (< %s %s))", number(low), r, r, number(new(big.Int).Add(low, size)))
	q.say("(and (<= %s %s) (<= %s %s))", number(first), times, times, number(last))
	return r
}

// number writes an int as a whole number. It's always one that fits.
func (q *question) number(v Value, where smtNode) smtNode {
	low, size := new(big.Int).Neg(q.half), new(big.Int).Lsh(q.half, 1)
	switch v := v.(type) {
	case VLit:
		return q.num(big.NewInt(v.V.(int64)))
	case VIf:
		c := q.cond(v.Cond, where, ifTrue|ifFalse)
		return q.pick(c, q.number(v.Then, q.under(where, c)), q.number(v.Else, q.under(where, q.not(c))))
	case VPrim:
		if !isNumber(v.Op) {
			break
		}
		sum := func(vs ...Value) *total {
			l := &total{map[string]*big.Int{}, new(big.Int)}
			for _, v := range vs {
				q.add(l, v, big.NewInt(1), where)
			}
			return l
		}
		if v.Op == "len" {
			return q.length(q.value(v.Args[0], where))
		}
		if _, _, times := multiple(v); times || v.Op == "+" || v.Op == "-" {
			return q.around(sum(v), low, size)
		}
		if name, ok := strings.CutPrefix(v.Op, cutTo); ok {
			q.wraps = true
			from, to := big.NewInt(limits[name][0]), big.NewInt(limits[name][1]+1)
			if to.Sub(to, from).Cmp(size) >= 0 { // it has all the bits
				return q.number(v.Args[0], where)
			}
			return q.around(sum(v.Args[0]), from, to)
		}
		return q.operation(v, where)
	}
	x := q.value(v, where)
	n := q.def('I', "(n %s)", x)
	if q.once("number " + x.name) {
		q.say("(= (mk %s) %s)", n, x)
		q.say("(and (<= %s %s) (< %s %s))", number(low), n, n, number(q.half))
		// A path between ints stands still, because every int is an island.
		if from, to, ok := ends(v); ok && where != nowhere {
			q.claim(q.same(n, q.number(from, where)))
			q.claim(q.same(n, q.number(to, where)))
		}
	}
	return n
}

// isNumber reports whether number knows an operation.
func isNumber(op string) bool {
	switch op {
	case "len", "+", "-", "*", "/", "%", "u/", "u%", "&", "|", "^", "&^", "<<", ">>", "u>>":
		return true
	}
	return strings.HasPrefix(op, cutTo)
}

// withConstant works out x op n exactly, if it knows how.
func (q *question) withConstant(op string, x smtNode, n int64) (r smtNode, ok bool) {
	switch {
	case op == ">>" && 0 <= n && n <= 30:
		return q.def('I', "(div %s %d)", x, int64(1)<<n), true // which rounds down
	case op == "u>>" && 0 <= n && n <= 30:
		op, n = "u/", 1<<n
	case n <= 0:
		return no, false
	}
	switch op {
	case "/", "%": // Go rounds towards 0
		by := q.def('I', "(ite (<= 0 %s) (div %s %d) (- (div (- %s) %d)))", x, x, n, x, n)
		if op == "/" {
			return by, true
		}
		return q.def('I', "(- %s (* %d %s))", x, n, by), true
	case "u/", "u%":
		if n == 1 {
			if op == "u/" {
				return x, true
			}
			return q.num(new(big.Int)), true
		}
		q.wraps = true
		whole := q.def('I', "(ite (<= 0 %s) %s (+ %s %s))", x, x, x, new(big.Int).Lsh(q.half, 1))
		if op == "u/" {
			return q.def('I', "(div %s %d)", whole, n), true
		}
		return q.def('I', "(mod %s %d)", whole, n), true
	}
	return no, false
}

// operation is one that isn't a sum: with a constant it's known exactly, and otherwise there's a rule.
func (q *question) operation(v VPrim, where smtNode) smtNode {
	x, y := q.number(v.Args[0], where), q.number(v.Args[1], where)
	if k, ok := v.Args[1].(VLit); ok {
		if r, ok := q.withConstant(v.Op, x, k.V.(int64)); ok {
			return r
		}
	}
	if v.Op == "*" || v.Op == "&" || v.Op == "|" || v.Op == "^" { // the order doesn't matter
		if x.name > y.name {
			x, y = y, x
		}
	}
	r := q.call('I', v.Op, x, y)
	if q.once("rule " + r.name) {
		q.say("(and (<= %s %s) (< %s %s))", number(new(big.Int).Neg(q.half)), r, r, number(q.half))
		if hasRule(v.Op) {
			q.claim(q.cond(rule(v), nowhere, ifTrue))
		}
	}
	return r
}

// ---- Everything else

func (q *question) values(vs []Value, where smtNode) []smtNode {
	out := make([]smtNode, len(vs))
	for i, v := range vs {
		out[i] = q.value(v, where)
	}
	return out
}

func (q *question) of(n smtNode) smtNode { // a number as a value
	u := q.def('U', "(mk %s)", n)
	q.say("(= (n %s) %s)", u, n)
	return u
}

// value writes anything, as something in U.
func (q *question) value(v Value, where smtNode) smtNode {
	switch v := v.(type) {
	case VVar:
		return q.constant('U', "var "+strconv.Itoa(v.Level))
	case VLit:
		return q.literal(v)
	case VIf:
		c := q.cond(v.Cond, where, ifTrue|ifFalse)
		return q.pick(c, q.value(v.Then, q.under(where, c)), q.value(v.Else, q.under(where, q.not(c))))
	case VPrim:
		return q.primitive(v, where)
	case VUniv:
		return q.constant('U', fmt.Sprintf("any %d %s", v.Level, v.Bound))
	case VEnd:
		return q.constant('U', fmt.Sprintf("end %v", v.One))
	case VData:
		return q.call('U', fmt.Sprintf("data %d", q.place(v.D)), q.values(v.Args, where)...)
	case VProj:
		return q.call('U', "."+v.Name, q.value(v.X, where))
	case VCon:
		if len(v.Dims) > 0 {
			break
		}
		x := q.call('U', fmt.Sprintf("con %d", q.place(v.C)), q.values(v.Args, where)...)
		if v.C.D.Struct && q.once("con "+x.name) {
			q.cons[v.C.D] = true
			for i, a := range v.Args {
				q.claim(q.same(q.field(v.C.D, i+1, x), q.value(a, nowhere)))
			}
		}
		return x
	case VApp:
		return q.call('U', "apply", q.value(v.Fn, where), q.value(v.Arg, where))
	case VElim:
		if v.Field == 0 || !v.D.Struct {
			return q.function(v)
		}
		x := q.value(v.X, where)
		q.structure(v, x, where)
		return q.field(v.D, v.Field, x)
	case VLoop:
		f := q.function(v)
		q.promises(v, f, where)
		return f
	case VLam:
		return q.function(v)
	}
	for _, o := range q.odd {
		if sameKind(o.v, v) && equal(q.level, o.v, v) {
			return o.as
		}
	}
	x := q.constant('U', fmt.Sprintf("odd %d", len(q.odd)))
	q.odd = append(q.odd, oddValue{v, x})
	return x
}

func sameKind(a, b Value) bool { return reflect.TypeOf(a) == reflect.TypeOf(b) }

func (q *question) field(d *Data, k int, x smtNode) smtNode {
	return q.call('U', "field "+strconv.Itoa(k)+" of "+strconv.Itoa(q.place(d)), x)
}

// structure says that a struct meets what its type requires, wherever it's there.
func (q *question) structure(v VElim, x, where smtNode) {
	there := q.constant('B', "there "+strconv.Itoa(q.place(v.D))+" "+x.name)
	q.claimUnder(where, there)
	if where == nowhere || !q.once("struct "+there.name) {
		return
	}
	q.parts = append(q.parts, structPart{v.D, v.Params, v.X})
	for _, r := range v.D.requires(v.Params, v.X) {
		q.claim(q.implies(there, q.cond(r, there, ifTrue)))
	}
	for i := range v.D.Names {
		if r := inRange(eval(v.Params, v.D.Cons[0].Fields[i]), structField(v.D, v.Params, i, v.X)); r != nil {
			q.claim(q.implies(there, q.cond(r, there, ifTrue)))
		}
	}
}

// claimUnder claims v where that is, unless it's known already for a place around it.
func (q *question) claimUnder(where, v smtNode) {
	if where == nowhere {
		return
	}
	for around, ok := where, true; ok; around, ok = q.outer[around] {
		if q.claimed["under "+around.name+" "+v.name] {
			return
		}
	}
	q.claimed["under "+where.name+" "+v.name] = true
	q.claim(q.implies(where, v))
}

// promises is about a loop in a pure func which ensures something. Nobody knows here how the loop ends,
// but what the func ensures of its result holds.
func (q *question) promises(v VLoop, f, where smtNode) {
	if where == nowhere || v.G == nil || v.G.Val == nil || len(v.G.Ensures) == 0 || q.loops > 30 {
		return
	}
	call := "loop " + f.name
	for _, a := range q.values(v.Of, nowhere) {
		call += " " + a.name
	}
	there := q.constant('B', call)
	q.claimUnder(where, there)
	if q.once("loop " + there.name) {
		q.loops++
		q.claim(q.implies(there, q.cond(v.G.promise(v.Of), there, ifTrue)))
	}
}

func (q *question) literal(v VLit) smtNode {
	kind := fmt.Sprintf("%T", v.V)
	switch x := v.V.(type) {
	case bool:
		if x {
			return smtNode{"T", 'U'}
		}
		return smtNode{"F", 'U'}
	case int64:
		return q.of(q.num(big.NewInt(x)))
	}
	n := q.constant('U', fmt.Sprintf("%s %q", kind, fmt.Sprintf("%#v", v.V)))
	if !q.once("literal " + n.name) {
		return n
	}
	q.consts[kind] = append(q.consts[kind], n.name)
	switch x := v.V.(type) {
	case string:
		q.strings = append(q.strings, v)
		q.claim(q.same(q.length(n), q.num(big.NewInt(int64(len(x))))))
	case float64:
		q.claim(q.call('B', "is a number", n))
		r := new(big.Rat).SetFloat64(x)
		q.say("(= %s (/ (to_real %s) (to_real %s)))", q.call('R', "real", n), number(r.Num()), number(r.Denom()))
	}
	return n
}

func (q *question) primitive(v VPrim, where smtNode) smtNode {
	switch {
	case isCond(v.Op):
		return q.pick(q.cond(v, where, ifTrue|ifFalse), smtNode{"T", 'U'}, smtNode{"F", 'U'})
	case isNumber(v.Op):
		return q.of(q.number(v, where))
	case v.Op == "nil":
		return smtNode{"nil", 'U'}
	case v.Op == "at":
		xs, i := q.value(v.Args[0], where), q.number(v.Args[1], where)
		if where != nowhere {
			q.key(v.Args[1], vInt, i)
		}
		q.indexed = true
		return q.call('U', "at", xs, i)
	case v.Op == "get":
		m, k := q.value(v.Args[0], where), q.value(v.Args[1], where)
		if where != nowhere {
			q.key(v.Args[1], v.Args[2], k)
		}
		return q.call('U', "get", m, k)
	case v.Op == "none" || v.Op == "empty": // one for each type of map would be the same
		x := q.call('U', v.Op)
		q.table(v, x)
		return x
	}
	x := q.call('U', "prim "+v.Op, q.values(v.Args, where)...)
	if !q.once("prim " + x.name) {
		return x
	}
	switch {
	case v.Op == "put" || v.Op == "del":
		q.table(v, x)
	case v.Op == "build", v.Op == opaque+"join", v.Op == opaque+"part", v.Op == opaque+"string":
		q.claim(q.same(q.plainLength(x), q.number(prim("len", v), nowhere)))
		q.each(v, vInt, x)
		if v.Op != "build" {
			q.texts = append(q.texts, v)
		}
	case v.Op == opaque+"decimal":
		q.texts = append(q.texts, v)
	case v.Op == "boxed":
		q.claim(q.same(q.call('U', "prim kind", x), q.value(v.Args[0], nowhere)))
		q.claim(q.same(q.call('U', "prim unboxed", q.value(v.Args[0], nowhere), x), q.value(v.Args[1], nowhere)))
		q.say("(not (= %s nil))", x)
	case v.Op == "kind":
		q.claim(q.same(q.call('U', "prim kind", smtNode{"nil", 'U'}), q.literal(VLit{""})))
	}
	return x
}

// plainLength is the length of something that was put together. Nobody has said yet that it's really there,
// so this doesn't say that the length isn't negative.
func (q *question) plainLength(xs smtNode) smtNode { return q.call('I', "len", xs) }

// table says what a map that was put together has.
func (q *question) table(v VPrim, x smtNode) {
	if !q.once("table " + x.name) {
		return
	}
	q.claim(q.same(q.call('B', "made", x), q.cond(prim("made", v), nowhere, ifTrue|ifFalse)))
	q.claim(q.same(q.plainLength(x), q.number(prim("len", v), nowhere)))
	q.each(v, v.Args[len(v.Args)-1], x)
}

// ---- Funcs

// A func is known by how it's written, with a hole for each part that doesn't depend on its own
// variables. If those parts are equal, then so are the funcs. The same goes for a loop, and for a
// switch that nobody can decide.

const inner = 1 << 30 // where the levels of the variables of such a func start

type shape struct {
	text  string
	bound bool // it depends on a variable of the func
}

func (q *question) function(v Value) smtNode {
	var holes []smtNode
	s := q.shape(v, 0, &holes, true)
	return q.call('U', "func "+s, holes...)
}

// shape writes v, which is inside of depth funcs. top is set for the func itself.
func (q *question) shape(v Value, depth int, holes *[]smtNode, top bool) string {
	if !top && !dependsInside(v) {
		*holes = append(*holes, q.value(v, nowhere))
		return "_"
	}
	all := func(name string, vs ...Value) string {
		out := "(" + name
		for _, v := range vs {
			out += " " + q.shape(v, depth, holes, false)
		}
		return out + ")"
	}
	switch v := v.(type) {
	case VVar:
		return fmt.Sprintf("x%d", v.Level-inner)
	case VLam:
		return "(func " + q.shape(v.Body(VVar{inner + depth, v.Name}), depth+1, holes, false) + ")"
	case VPrim:
		return all(fmt.Sprintf("%q", v.Op), v.Args...)
	case VIf:
		return all("if", v.Cond, v.Then, v.Else)
	case VApp:
		return all("apply", v.Fn, v.Arg)
	case VProj:
		return all("."+v.Name, v.X)
	case VData:
		return all(fmt.Sprintf("data %d", q.place(v.D)), v.Args...)
	case VCon:
		if len(v.Dims) == 0 {
			return all(fmt.Sprintf("con %d", q.place(v.C)), v.Args...)
		}
	case VElim:
		if v.Field > 0 && v.D.Struct {
			return all(fmt.Sprintf("field %d of %d", v.Field, q.place(v.D)), v.X)
		}
		return all(fmt.Sprintf("switch %d", q.place(v.D)), append([]Value{v.X}, v.Cases...)...)
	case VLoop:
		return all(fmt.Sprintf("loop %d", v.N), append([]Value{v.Cond, v.Step}, v.Args...)...)
	}
	for i, o := range q.odd {
		if sameKind(o.v, v) && equal(q.level, o.v, v) {
			return fmt.Sprintf("odd%d", i)
		}
	}
	q.odd = append(q.odd, oddValue{v, q.constant('U', fmt.Sprintf("odd %d", len(q.odd)))})
	return fmt.Sprintf("odd%d", len(q.odd)-1)
}

// dependsInside reports whether v has a variable of a func around it.
func dependsInside(v Value) bool {
	any := func(vs ...Value) bool { return slices.ContainsFunc(vs, dependsInside) }
	switch v := v.(type) {
	case VVar:
		return v.Level >= inner && v.Level < inner+1<<20
	case VLit, VUniv, VInterval, VEnd:
		return false
	case VPrim:
		return any(v.Args...)
	case VIf:
		return any(v.Cond, v.Then, v.Else)
	case VApp:
		return any(v.Fn, v.Arg)
	case VProj:
		return any(v.X)
	case VData:
		return any(v.Args...)
	case VCon:
		return any(v.Args...) || any(v.Dims...)
	case VElim:
		return any(v.X) || v.Field == 0 && any(v.Cases...)
	case VLam:
		return any(v.Body(VVar{inner + 1<<20, v.Name}))
	case VLoop:
		return any(v.Cond, v.Step) || any(v.Args...)
	}
	return true
}

// ---- What goes for each key

func (q *question) key(v, ty Value, as smtNode) {
	name := q.value(ty, nowhere).name
	if as.sort == 'U' && equal(q.level, ty, vInt) {
		as = q.number(v, nowhere)
	}
	for i, k := range q.keys {
		if k.ty == name && k.as == as {
			q.keys[i].rounds = min(k.rounds, q.rounds)
			return
		}
	}
	if len(q.keys) < mostKeys {
		q.keys = append(q.keys, smtKey{v, name, as, q.rounds})
	}
}

func (q *question) each(v VPrim, ty Value, as smtNode) {
	name := q.value(ty, nowhere).name
	if q.once("each " + v.Op + as.name) {
		q.eachs = append(q.eachs, &smtEach{v: v, ty: name, as: as, rounds: q.rounds})
	}
}

// try says what e says about the key k.
func (q *question) try(e *smtEach, k smtKey) {
	switch e.v.Op {
	case "every":
		q.claim(q.implies(e.as, q.cond(instance(e.v, k.v), e.as, ifTrue)))
	case "none", "empty", "put", "del":
		key := q.value(k.v, nowhere)
		ty := e.v.Args[len(e.v.Args)-1]
		q.claim(q.same(q.has(e.as, key), q.cond(prim("has", e.v, k.v, ty), nowhere, ifTrue|ifFalse)))
		if e.v.Op == "put" || e.v.Op == "del" {
			q.claim(q.same(q.call('U', "get", e.as, key), q.value(prim("get", e.v, k.v, ty), nowhere)))
		}
	default:
		if at := prim("at", e.v, k.v); !isAtOf(at, e.v) {
			q.claim(q.same(q.call('U', "at", e.as, k.as), q.value(at, nowhere)))
		}
	}
}

func isAtOf(at Value, xs VPrim) bool {
	p, ok := at.(VPrim)
	if !ok || p.Op != "at" {
		return false
	}
	y, ok := p.Args[0].(VPrim)
	return ok && y.Op == xs.Op
}

// finish says what has to wait until everything else is there.
func (q *question) finish() {
	tries := 0
	for more := true; more && tries < mostTries; {
		more = false
		for i := 0; i < len(q.eachs); i++ {
			e := q.eachs[i]
			for ; e.done < len(q.keys) && tries < mostTries; e.done++ {
				k := q.keys[e.done]
				if q.rounds = max(e.rounds, k.rounds) + 1; k.ty != e.ty || q.rounds > mostRounds {
					continue
				}
				tries++
				q.try(e, k)
				more = true
			}
		}
	}
	q.rounds = mostRounds
	q.count()
	// Two strings that were put together can only be equal if the parts allow it.
	texts := make([]Value, 0, len(q.texts))
	for _, t := range q.texts {
		texts = append(texts, t)
	}
	n := len(texts)
	for _, s := range q.strings {
		texts = append(texts, s)
	}
	for i := range min(n, 40) {
		for _, b := range texts[i+1:] {
			if v := sameLetters(texts[i], b); v != nil {
				q.claim(q.implies(q.same(q.value(texts[i], nowhere), q.value(b, nowhere)), q.cond(v, nowhere, ifTrue)))
			}
		}
	}
	if q.indexed {
		for i := 0; i < len(q.strings); i++ {
			s := q.strings[i]
			for j, b := range []byte(s.V.(string)[:min(len(s.V.(string)), 40)]) {
				q.claim(q.same(q.call('U', "at", q.literal(s), q.num(big.NewInt(int64(j)))), q.of(q.num(big.NewInt(int64(b))))))
			}
		}
	}
	// A struct is what its fields say.
	for i := 0; i < len(q.parts); i++ {
		p := q.parts[i]
		x := q.value(p.x, nowhere)
		if p.d.Partial || !q.cons[p.d] && !q.alike[x] || !q.once(fmt.Sprintf("whole %d %s", q.place(p.d), x.name)) {
			continue
		}
		fields := make([]smtNode, len(p.d.Names))
		for k := range fields {
			fields[k] = q.field(p.d, k+1, x)
		}
		q.claim(q.same(x, q.call('U', fmt.Sprintf("con %d", q.place(p.d.Cons[0])), fields...)))
	}
	kinds := make([]string, 0, len(q.consts))
	for k := range q.consts {
		kinds = append(kinds, k)
	}
	slices.SortFunc(kinds, cmp.Compare)
	for _, k := range kinds {
		if len(q.consts[k]) > 1 {
			q.say("(distinct %s)", strings.Join(q.consts[k], " "))
		}
	}
}
