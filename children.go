package main

// children.go: a controller that makes one object for each item of a list.
//
//	settles allThere
//	pure func allThere(site S, c Cluster) bool {
//		return every(site.Spec.Hosts, func(i int, host string) bool { ... c.Deployments[...] ... })
//	}
//
// To prove that something holds for every item, the checker picks one item at the start of a run,
// about which it knows nothing. Then it follows what happens to the objects of that item only. So a
// loop needs no invariant from the user: before each round, either its turn is still to come, or it
// already has what it needs.
//
//	∀ j, turn ≤ j ∨ ok j

import (
	"go/token"
	"slices"
	"strings"
)

// pieces is a match, taken apart into what has to hold one by one.
type pieces struct {
	terms     []Term
	owners    []Term // for each object that Owns looks at: whoever breaks a piece also wakes us
	whose     []int  // which of the keys that object has
	keys      []Term // the objects that the match looks at
	field     []int
	again     []bool // the same object was there before
	env       Env    // what they are about
	site, all int    // where that has the two parameters of the match
	index     []Value
	used      int // how many of those the match is about
	key       Value
}

// someIndex has the names of the items that were picked, for lists in lists.
var someIndex = []string{"some i", "some j", "some k"}

// whereIn is the name of the place of the object that was picked in a list, which is one of the
// rounds of a loop too.
const whereIn = "(where that is in the list)"

// pick chooses the items, and takes the match apart.
func (c Ctx) pick() Ctx {
	w := c.World
	p := &pieces{}
	w.pieces = p
	hide := func(name string, ty Value) Value {
		c = c.hidden(name, ty)
		return c.Env[c.level()-1]
	}
	site := hide("(any site)", w.site)
	p.site = c.level() - 1
	all := hide("(any cluster)", w.all)
	p.all = c.level() - 1
	for _, name := range someIndex {
		p.index = append(p.index, hide(name, vInt))
	}
	key := c.wholeKey(hide("some key", w.keyType))
	p.key = key
	goal := w.whole(p.index, key, apply(apply(w.match.Val, site), all), 0, false)
	list := conjuncts2(goal)
	type about struct {
		piece int
		field int
		key   Value
	}
	var abouts []about
	for n, v := range list {
		for f := range w.all.D.Names {
			m, elem := c.table(all, f)
			if _, ok := w.wakes[elem.(VData).D.Name]; !ok {
				continue
			}
			for _, k := range keysOf(c.level(), v, m, nil) {
				abouts = append(abouts, about{n, f, k})
			}
		}
	}
	others := map[int]Value{}
	for _, a := range abouts {
		if others[a.field] == nil {
			_, elem := c.table(all, a.field)
			o := hide("(somebody else's "+strings.ToLower(shortName(elem.(VData).D.Name))+")", elem)
			if w.wakes[elem.(VData).D.Name].owner { // the others are noticed
				c = c.assume(c.isControlled(o, elem), false)
			}
			others[a.field] = o
		}
	}
	p.env = c.Env
	for _, v := range list {
		p.terms = append(p.terms, c.quote(v))
	}
	for n, a := range abouts {
		m, elem := c.table(all, a.field)
		has, get := prim("has", m, a.key, w.keyType), prim("get", m, a.key, w.keyType)
		// If somebody deletes it, or puts another one there, is this still so?
		in := func(m Value) Value {
			env := append(Env(nil), c.Env...)
			env[p.all] = with(all, w.all, m, w.all.D.Names[a.field])
			return eval(env, p.terms[a.piece])
		}
		anyway := both(in(prim("del", m, a.key, w.keyType)), in(prim("put", m, a.key, others[a.field], w.keyType)))
		if !w.wakes[elem.(VData).D.Name].all {
			p.owners = append(p.owners, c.quote(either(c.noticedIn(has, get, a.key, elem.(VData)), anyway)))
			p.whose = append(p.whose, len(p.keys))
		}
		p.keys = append(p.keys, c.quote(a.key))
		p.field = append(p.field, a.field)
		p.again = append(p.again, slices.ContainsFunc(abouts[:n], func(b about) bool { return b.field == a.field && equal(c.level(), a.key, b.key) }))
	}
	return c
}

// whole replaces each every in v by what it says about the item that was picked. In v, those are
// only joined by && and ||, or behind a condition.
func (w *world) whole(index []Value, key, v Value, depth int, keyUsed bool) Value {
	w.pieces.used = max(w.pieces.used, depth)
	switch v := v.(type) {
	case VIf:
		in := func(v Value) func() Value { return func() Value { return w.whole(index, key, v, depth, keyUsed) } }
		cond := v.Cond
		if isLit(v.Else, false) || isLit(v.Then, true) {
			cond = in(cond)()
		}
		return choose(cond, in(v.Then), in(v.Else))
	case VPrim:
		if v.Op != "every" || depth >= len(index) {
			break
		}
		if t, ok := v.Args[2].(VData); ok && t.D == w.keyType.D && !keyUsed {
			return w.whole(index, key, instance(v, key), depth, true)
		}
		if t, ok := v.Args[2].(VPrim); ok && t.Op == "int" {
			return w.whole(index, key, instance(v, index[depth]), depth+1, keyUsed)
		}
	}
	return v
}

func isLit(v Value, b bool) bool { l, ok := v.(VLit); return ok && l.V == any(b) }

// conjuncts2 takes a && b apart, also behind a condition.
func conjuncts2(v Value) (all []Value) {
	x, ok := v.(VIf)
	switch {
	case isLit(v, true):
		return nil
	case ok && isLit(x.Else, false):
		return append(conjuncts2(x.Cond), conjuncts2(x.Then)...)
	case ok && isLit(x.Else, true):
		for _, b := range conjuncts2(x.Then) {
			all = append(all, implies(x.Cond, b))
		}
		return all
	case ok && isLit(x.Then, true):
		for _, b := range conjuncts2(x.Else) {
			all = append(all, either(x.Cond, b))
		}
		return all
	}
	return []Value{v}
}

// keysOf finds which keys of the map m the value v looks at.
func keysOf(level int, v, m Value, known []Value) []Value {
	switch v := v.(type) {
	case VPrim:
		if (v.Op == "has" || v.Op == "get") && equal(level, v.Args[0], m) {
			for _, k := range known {
				if equal(level, k, v.Args[1]) {
					return known
				}
			}
			return append(known, v.Args[1])
		}
		for _, a := range v.Args {
			known = keysOf(level, a, m, known)
		}
	case VCon:
		for _, a := range v.Args {
			known = keysOf(level, a, m, known)
		}
	case VElim:
		known = keysOf(level, v.X, m, known)
	case VIf:
		for _, a := range []Value{v.Cond, v.Then, v.Else} {
			known = keysOf(level, a, m, known)
		}
	}
	return known
}

// piece works out one of the terms for a cluster.
func (c Ctx) piece(t Term, site, all Value) Value {
	w := c.World
	env := append(Env(nil), w.pieces.env...)
	env[w.pieces.site], env[w.pieces.all] = c.copy(site, w.site), c.copy(all, w.all)
	return eval(env, t)
}

func (c Ctx) matches(site, all Value) Value {
	var vs []Value
	for _, t := range c.World.pieces.terms {
		vs = append(vs, c.piece(t, site, all))
	}
	return both(vs...)
}

// ---- Loops

// progress is what may hold before each round of a loop that writes to the cluster.
type progress struct {
	id   int // to say which one was dropped
	kind int // 0 if it always holds, 1 and up if it depends on a counter
	term Term
	from Value // for an object that nobody has changed yet: the cluster when the loop began
	at   int   // and which of the keys it is
	errs int   // or something failed, and an error is in this slice. It's 0 for none, or 1 more than the variable
	list *listing
}

// listing is a list from the cluster, whose items are the objects in a table with these keys.
type listing struct {
	keys, table Value
	field       int
}

// goals gives what a loop can keep: the pieces of the match, those about owners, and that an object
// that was picked is as it was, or gone.
//
// What depends on a counter is only of use if it doesn't always hold.
func (c Ctx) goals(s *For, counters []counter, errs []int, drop map[dropped]bool) (all []progress) {
	defer func() {
		if c.careful() { // it goes on after something failed, and looks at that later
			for _, g := range all {
				for _, id := range errs {
					g.errs = id + 1
					all = append(all, g)
				}
			}
		}
		all = slices.DeleteFunc(all, func(g progress) bool {
			always := g
			always.kind = 0
			plain := g
			plain.errs = 0
			return drop[g.dropped(s)] || g.kind > 0 && !drop[always.dropped(s)] || g.errs > 0 && !drop[plain.dropped(s)]
		})
	}()
	p := c.World.pieces
	kinds := len(counters)*len(c.turns()) + 1
	n := 0
	for _, t := range append(append([]Term(nil), p.terms...), p.owners...) {
		for kind := range kinds {
			all = append(all, progress{id: n, kind: kind, term: t})
		}
		n++
	}
	for k := range p.keys {
		if p.again[k] {
			continue
		}
		for kind := range kinds {
			all = append(all, progress{id: n, kind: kind, from: c.Now, at: k})
		}
		n++
	}
	for _, l := range c.Listed {
		if len(counters) > 0 {
			all = append(all, progress{id: n, list: &l})
		}
		n++
	}
	return all
}

// waiting says that the objects of a list which it's not the turn of yet are as they were.
func (l *listing) waiting(c Ctx, turn Value) Value {
	now, _ := c.table(c.Now, l.field)
	key := c.World.keyType
	return VPrim{Op: "every", Args: []Value{l.keys, VLam{"j", func(j Value) Value {
		return VLam{"key", func(k Value) Value {
			k = c.wholeKey(k)
			return either(prim("<", j, turn), both(prim("has", now, k, key), prim("same", prim("get", now, k, key), prim("get", l.table, k, key))))
		}}
	}}, vInt, VLit{false}}}
}

func (g progress) says(c Ctx, counters []counter) Value {
	if g.errs > 0 {
		failed := prim("<", VLit{int64(0)}, prim("len", c.Env[c.current(g.errs-1)]))
		g.errs = 0
		return either(failed, g.says(c, counters))
	}
	if g.list != nil {
		return g.list.waiting(c, c.Env[c.current(counters[0].id)])
	}
	var v Value
	if g.from == nil {
		v = c.piece(g.term, c.Site, c.Now)
	} else {
		v = c.untouched(g.from, g.at)
	}
	if g.kind == 0 {
		return v
	}
	n := g.kind - 1
	turns := c.turns()
	i, turn := c.Env[c.current(counters[n/len(turns)].id)], turns[n%len(turns)]
	if g.from == nil {
		return either(prim("<=", i, turn), v)
	}
	return either(prim("<", turn, i), v)
}

// untouched says that an object is as it was, if it's still there.
func (c Ctx) untouched(from Value, n int) Value {
	w := c.World
	k := c.piece(w.pieces.keys[n], c.Site, c.Now)
	was, _ := c.table(from, w.pieces.field[n])
	now, _ := c.table(c.Now, w.pieces.field[n])
	if equal(c.level(), was, now) {
		return VLit{true}
	}
	return implies(prim("has", now, k, w.keyType),
		both(prim("has", was, k, w.keyType), prim("same", prim("get", now, k, w.keyType), prim("get", was, k, w.keyType))))
}

// turns are the rounds that may be about what was picked.
func (c Ctx) turns() []Value {
	p := c.World.pieces
	return append(p.index[:p.used:p.used], c.Where...)
}

// askedBefore is thrown if a round reads from the cluster: later ones may look at the same object.
const askedBefore = -999

// These say that a round changes the object, or something in the cluster.
const changesSite, changesCluster = -996, -995

func (g progress) dropped(s *For) dropped { return dropped{s, -1000 - g.id - 1000*g.errs, g.kind} }

// passing gives the counters that go up by one from the start of a slice, so that a round is about
// an item each.
func passing(all []counter) (up []counter) {
	for _, i := range all {
		if !i.down {
			up = append(up, i)
		}
	}
	return up
}

// ---- Errors of several rounds
//
//	for ... { if err := ...; err != nil { errs = append(errs, err) } }
//	return ctrl.Result{}, errors.Join(errs...)
//
// If something failed in one of the rounds so far, then there is an error in errs. That's a failure
// like any other after the loop: Reconcile has to return it.
//
//	failed = nil ∨ ∃ w, errs[w] ≠ nil

// errorLists finds the slices of errors among these variables.
func (c Ctx) errorLists(ids []int) (errs []int) {
	for _, id := range ids {
		if ty := c.Locals[c.current(id)].Type; isSlice(ty) {
			if e, ok := ty.(VPrim).Args[0].(VPrim); ok && e.Op == "error" {
				errs = append(errs, id)
			}
		}
	}
	return errs
}

// noErrors says that these slices are empty, for a loop in which nothing fails.
func (c Ctx) noErrors(errs []int) Value {
	var vs []Value
	for _, id := range errs {
		vs = append(vs, prim("==", prim("len", c.Env[c.current(id)]), VLit{int64(0)}))
	}
	return both(vs...)
}

// collecting marks in dropped that a slice of errors doesn't say what failed.
const collecting = -998

// noFirst is the same for: if there are errors, then the first one isn't nil, as for errs[0].
const noFirst = -997

func firstError(errs Value) Value {
	return either(prim("==", prim("len", errs), VLit{int64(0)}), hasError(errs, VLit{int64(0)}))
}

// collects finds the slices of errors that a loop changes, and takes it that one of them has what
// failed in the rounds before. was is from before the loop.
func (c Ctx) collects(was Ctx, s *For, ids []int, drop map[dropped]bool) Ctx {
	before := c.Collects
	c.Collects = nil
	if c.World == nil || c.World.good || !c.writesCluster(s, nil) {
		return c
	}
	for _, id := range ids {
		ty := c.Locals[c.current(id)].Type
		if !isSlice(ty) || drop[dropped{s, id, collecting}] {
			continue
		}
		if e, ok := ty.(VPrim).Args[0].(VPrim); !ok || e.Op != "error" {
			continue
		}
		// What an earlier loop left in there is still in there, or this loop doesn't keep it.
		c.Failures = slices.DeleteFunc(slices.Clone(c.Failures), func(f failure) bool {
			errs := was.Env[was.current(id)]
			there := hasError(errs, prim("-", prim("len", errs), VLit{int64(1)}))
			for k := before; k != nil; k = k.before {
				there = either(there, hasError(errs, k.at))
			}
			return was.proves(either(prim("same", f.err, null(VPrim{Op: "error"})), there))
		})
		c = c.hidden("(what failed before)", VPrim{Op: "error"})
		err := c.Env[c.level()-1]
		c = c.hidden("(where that is)", vInt)
		at := c.Env[c.level()-1]
		c = c.assume(either(prim("same", err, null(VPrim{Op: "error"})), hasError(c.Env[c.current(id)], at)), true)
		c.Failures = append(c.Failures[:len(c.Failures):len(c.Failures)], failure{err: err, at: s.At})
		first := !drop[dropped{s, id, noFirst}] && was.proves(firstError(was.Env[was.current(id)]))
		if first {
			c = c.assume(firstError(c.Env[c.current(id)]), true)
		}
		c.Collects = &collected{id, err, at, first, before}
		return c
	}
	return c
}

// collected says which one that is.
type collected struct {
	id      int
	err, at Value
	first   bool
	before  *collected // for an earlier loop
}

func hasError(errs, at Value) Value {
	return both(prim("<=", VLit{int64(0)}, at), prim("<", at, prim("len", errs)), negate(prim("same", prim("at", errs, at), null(VPrim{Op: "error"}))))
}

// collected is what has to hold at the end of a round, if something failed in it.
func (c Ctx) collected(s *For, top Ctx, drop map[dropped]bool) Value {
	k := top.Collects
	if k == nil {
		return VLit{false}
	}
	errs := c.Env[c.current(k.id)]
	// It's the same one as before, or the one that was added last.
	there := either(hasError(errs, k.at), hasError(errs, prim("-", prim("len", errs), VLit{int64(1)})))
	ok := c.proves(either(prim("same", k.err, null(VPrim{Op: "error"})), there))
	for _, f := range c.Failures[len(top.Failures):] {
		goal := either(prim("same", f.err, null(VPrim{Op: "error"})), there)
		for _, k := range f.ok {
			goal = either(goal, c.errorOf(k, f.err))
		}
		ok = ok && c.proves(goal)
	}
	if !ok {
		panic(dropped{s, k.id, collecting})
	}
	if k.first && !c.proves(firstError(errs)) {
		panic(dropped{s, k.id, noFirst})
	}
	return there
}

// ---- Lists

// listed says what List found, in a good run. Each item is an object in the cluster, and the object
// that was picked is one of them, if it is there and the options ask for it.
//
//	∀ i < len items, has (keys i) ∧ items i = get (keys i)
//	has key ∧ asked key → where < len items ∧ keys where = key
func (c Ctx) listed(pos token.Pos, before Ctx) Ctx {
	w := c.World
	_, ptr, ty := before.object(c.Args[2])
	if !w.good {
		return c
	}
	if ty == nil {
		return c
	}
	i := c.find(ptr)
	if i < 0 {
		return c
	}
	list := c.Held[i].Val
	items, itemsType := part(list, *ty, "Items")
	if items == nil || !isSlice(itemsType) {
		return c
	}
	elem, ok := itemsType.(VPrim).Args[0].(VData)
	if !ok {
		return c
	}
	field := c.kindOf(elem)
	if field < 0 || w.phase == careful && !c.Live && !w.neverWrites(field) {
		return c
	}
	n := prim("len", items)
	c = c.hidden("(the names in the list)", VPrim{Op: "[]", Args: []Value{w.keyType}})
	keys := c.Env[c.level()-1]
	c = c.hidden(whereIn, vInt)
	where := c.Env[c.level()-1]
	c = c.assume(prim("==", prim("len", keys), n), true)
	m, _ := c.table(c.Now, field)
	at := func(i Value) Value {
		k := c.wholeKey(prim("at", keys, i))
		return c.calledBy(prim("get", m, k, w.keyType), k, elem)
	}
	asked, all := c.askedFor(pos, before, elem)
	listed := func(k Value) Value {
		v := c.calledBy(prim("get", m, k, w.keyType), k, elem)
		return both(prim("has", m, k, w.keyType), asked(v), c.notGoing(v, elem))
	}
	each := VPrim{Op: "every", Args: []Value{keys, VLam{"i", func(Value) Value {
		return VLam{"key", func(k Value) Value {
			return listed(c.wholeKey(k))
		}}
	}}, vInt, VLit{false}}}
	c = c.assume(each, true)
	// If there are any, then there is a first one.
	first := c.wholeKey(prim("at", keys, VLit{int64(0)}))
	c = c.assume(implies(prim("<", VLit{int64(0)}, n), both(prim("has", m, first, w.keyType), asked(c.calledBy(prim("get", m, first, w.keyType), first, elem)))), true)
	c = c.assume(implies(prim("<", VLit{int64(0)}, n), c.notGoing(c.calledBy(prim("get", m, first, w.keyType), first, elem), elem)), true)
	// No object is in there twice.
	c = c.assume(VPrim{Op: "every", Args: []Value{keys, VLam{"i", func(i Value) Value {
		return VLam{"key", func(k Value) Value {
			return VPrim{Op: "every", Args: []Value{keys, VLam{"j", func(j Value) Value {
				return VLam{"other", func(o Value) Value {
					return either(prim("==", i, j), negate(sameKey(w.keyType, c.wholeKey(k), c.wholeKey(o))))
				}}
			}}, vInt, VLit{false}}}
		}}
	}}, vInt, VLit{false}}}, true)
	c.Listed = append(c.Listed[:len(c.Listed):len(c.Listed)], listing{keys, m, field})
	if all {
		k := w.pieces.key
		there := both(prim("has", m, k, w.keyType), asked(c.calledBy(prim("get", m, k, w.keyType), k, elem)))
		c = c.assume(implies(there, both(prim("<=", VLit{int64(0)}, where), prim("<", where, n), sameKey(w.keyType, prim("at", keys, where), k))), true)
	}
	c.Where = append(c.Where[:len(c.Where):len(c.Where)], where)
	return c.putAt(ptr, with(list, *ty, VPrim{Op: "build", Args: []Value{n, VLam{"i", at}}}, "Items"))
}

// askedFor gives what the options of a List ask of an object. all is false if there are some that
// aren't known here: then an object that isn't in the list may still be in the cluster.
func (c Ctx) askedFor(at token.Pos, before Ctx, elem VData) (func(v Value) Value, bool) {
	all := true
	var tests []func(v Value) Value
	opts := c.Args[3]
	n, ok := prim("len", opts).(VLit)
	if !ok {
		return func(Value) Value { return VLit{true} }, false
	}
	for i := range n.V.(int64) {
		o, ok := prim("at", opts, VLit{i}).(VPrim)
		if !ok || o.Op != "boxed" {
			all = false
			continue
		}
		val := o.Args[1]
		switch tag, _ := textOf(o.Args[0]); tag {
		case "client.InNamespace":
			tests = append(tests, func(v Value) Value {
				ns, _ := part(v, elem, "ObjectMeta", "Namespace")
				// Without a namespace, it looks at all of them.
				return either(prim("same", val, VLit{""}), prim("same", ns, val))
			})
		case "client.MatchingLabels":
			if labels, _ := part(prim("at", c.Args[2], VLit{int64(0)}), elem, "ObjectMeta", "Labels"); labels == nil {
				all = false
				continue
			}
			str := VPrim{Op: "string"}
			tests = append(tests, func(v Value) Value {
				labels, _ := part(v, elem, "ObjectMeta", "Labels")
				return VPrim{Op: "every", Args: []Value{val, VLam{"label", func(k Value) Value {
					return VLam{"want", func(x Value) Value {
						return both(prim("has", labels, k, str), prim("same", prim("get", labels, k, str), x))
					}}
				}}, str, VLit{true}}}
			})
		default:
			all = false
		}
	}
	c.onlyMine(at, opts, "what is asked for here")
	return func(v Value) Value {
		var vs []Value
		for _, t := range tests {
			vs = append(vs, t(v))
		}
		return both(vs...)
	}, all
}

// controlledBy is metav1.IsControlledBy(&a, &b) in a pure func or a contract, where there is no
// memory to point to. It's nil for everything else.
func (c Ctx) controlledBy(e *Call) Term {
	id, ok := e.Fn.(*Ident)
	if !ok || len(e.Args) != 2 || c.Globals[id.Name] == nil || c.Globals[id.Name].Decl == nil {
		return nil
	}
	if path, own := c.origin(c.Globals[id.Name].Decl.Name); path != metaPath || own != "IsControlledBy" {
		return nil
	}
	var vs, ts [2]Value
	for i, a := range e.Args {
		p, ok := a.(*AddressOf)
		if !ok {
			return nil
		}
		t, ty := c.infer(p.X)
		vs[i], ts[i] = eval(c.Env, t), ty
	}
	refs, _ := part(vs[0], ts[0], "ObjectMeta", "OwnerReferences")
	uid, _ := part(vs[1], ts[1], "ObjectMeta", "UID")
	if refs == nil || uid == nil {
		return nil
	}
	return c.quote(controlled(refs, uid))
}
