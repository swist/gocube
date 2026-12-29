package main

// finalizes.go: controllers that clean up before their object goes.
//
//	settles upToDate
//	finalizes cleanedUp
//
// An object with a finalizer stays when somebody deletes it. It only gets a DeletionTimestamp, and it
// goes once the last finalizer has been taken off. finalizes says what has to be so by then, and it's
// about two things:
//
//	safe    if the finalizer isn't there, then the cluster is clean. Every single write keeps
//	        that, whatever the run has read, and if it fails or stops halfway.
//	done    a good run for an object that is being deleted ends without the finalizer, or it gets
//	        closer to that and something starts another one.
//
//	¬finalizer → clean        □ (always)
//	deleted ⇝ ¬finalizer
//
// The first one holds before the finalizer is there too, so nothing that needs cleaning up can be made
// too early. For that, runs of the third kind keep track of what is really on the server, next to what
// they read: careful runs.

import (
	"go/token"
	"slices"
	"strings"
)

// phase is what a check of the body is about.
type phase int

const (
	alive    phase = iota // nobody has deleted the object
	deleting              // it has a DeletionTimestamp
	careful               // either, and requests may fail while c.Site and c.Now are what is there
)

func (c Ctx) careful() bool { return c.World.phase == careful }

// ---- Finalizers

const (
	hasFinalizer = opaque + "has finalizer"
	withFin      = opaque + "with finalizer"
	withoutFin   = opaque + "without finalizer"
)

// finalizerIn says whether a list of finalizers has this one.
func finalizerIn(list, name Value) Value {
	str := VPrim{Op: "string"}
	if x, ok := isCopy(list); ok {
		list = x.Args[0]
	}
	switch v := list.(type) {
	case VIf:
		return choose(v.Cond, func() Value { return finalizerIn(v.Then, name) }, func() Value { return finalizerIn(v.Else, name) })
	case VPrim:
		switch v.Op {
		case withFin:
			return either(sameKey(str, v.Args[1], name), finalizerIn(v.Args[0], name))
		case withoutFin:
			return both(negate(sameKey(str, v.Args[1], name)), finalizerIn(v.Args[0], name))
		}
	}
	if n, ok := prim("len", list).(VLit); ok { // it's written down
		var any Value = VLit{false}
		for i := range n.V.(int64) {
			any = either(any, sameKey(str, prim("at", list, VLit{i}), name))
		}
		return any
	}
	return prim(hasFinalizer, list, name)
}

// stays says that the object has the finalizer of this controller.
func (c Ctx) stays(site Value) Value {
	list, _ := part(site, c.World.site, "ObjectMeta", "Finalizers")
	return finalizerIn(list, c.World.fin)
}

// deleted says that somebody has deleted this object.
func deleted(v, ty Value) Value {
	at, t := part(v, ty, "ObjectMeta", "DeletionTimestamp")
	if at == nil {
		return VLit{false}
	}
	return negate(prim("same", at, null(t)))
}

// safe is what always holds.
func (c Ctx) safe() Value { return either(c.stays(c.Site), c.matches(c.Site, c.Now)) }

// finalizer looks for the name that this package gives to controllerutil.
func (ck *Checker) finalizer(at token.Pos) (name Value) {
	in := Ctx{Checker: ck}
	for _, d := range ck.Decls {
		if d.Std || d.Body == nil {
			continue
		}
		visit(d.Body, func(n any) {
			call, ok := n.(*Call)
			if !ok || len(call.Args) != 2 {
				return
			}
			own := ""
			switch f := call.Fn.(type) {
			case *Sel:
				own = f.Name
			case *Ident:
				_, own, _ = strings.Cut(f.Name, ".")
			}
			if own != "AddFinalizer" && own != "RemoveFinalizer" {
				return
			}
			var v Value
			if try(func() { v = eval(nil, in.check(call.Args[1], VPrim{Op: "string"})) }) != nil {
				fail(call.Args[1].Pos(), "with finalizes, the name of the finalizer has to be a constant")
			}
			if name != nil && !equal(0, name, v) {
				fail(call.Args[1].Pos(), "with finalizes, a controller can only have one finalizer for now, and there's another one")
			}
			name = v
		})
	}
	if name == nil {
		fail(at, "finalizes is about a finalizer, and nothing here calls controllerutil.AddFinalizer or RemoveFinalizer")
	}
	return name
}

// samePatch says whether a merge patch leaves out the finalizers, because they are as they were in base.
func (c Ctx) samePatch(base, list Value) Value {
	v, ok := list.(VPrim)
	if !ok || v.Op != withFin && v.Op != withoutFin {
		return nil
	}
	from := v.Args[0]
	if x, ok := isCopy(from); ok {
		from = x.Args[0]
	}
	if x, ok := isCopy(base); ok {
		base = x.Args[0]
	}
	if !equal(c.level(), from, base) && !c.proves(prim("same", from, base)) {
		return nil
	}
	if has := finalizerIn(base, v.Args[1]); v.Op == withFin {
		return has
	} else {
		return negate(has)
	}
}

// stillThere says that v, which a good run found, isn't on its way out. What is being deleted does go
// in the end, and if that wakes the controller, then it's called again after that.
func (c Ctx) stillThere(v Value, ty VData) Ctx { return c.assume(c.notGoing(v, ty), true) }

func (c Ctx) notGoing(v Value, ty VData) Value {
	w := c.World
	if !w.good || w.phase == careful {
		return VLit{true}
	}
	owns, watched := w.owned[ty.D.Name]
	switch {
	case watched && !owns:
		return negate(deleted(v, ty))
	case owns:
		return negate(both(deleted(v, ty), c.isControlled(v, ty)))
	}
	return VLit{true}
}

// ---- Runs for an object that is being deleted

// gone is for the end of a good run in which the object is being deleted.
func (c Ctx) gone(at token.Pos, out []Value) {
	w := c.World
	clean := c.matches(c.Site, c.Now)
	if c.proves(both(negate(c.stays(c.Site)), clean)) {
		return
	}
	if again := c.proves(c.again(out)); c.Wrote || again {
		if !w.clean && (c.Woke || again) && c.proves(clean) {
			w.flags["another run"] = true // then the next one has to do it
			return
		}
		if c.oneMore(out) {
			w.flags["closer while deleting"] = true
			return
		}
	}
	if c.proves(clean) && c.proves(c.again(out)) {
		fail(at, "%s may hold already when a good run begins, and it can still end here with the finalizer on. Then the next run can end like that too. Maybe it waits for something that %s says nothing about", w.match.Decl.Name, w.match.Decl.Name)
	}
	if c.proves(clean) {
		fail(at, "a good run can end here with the finalizer still on the %s that is being deleted, and nothing calls Reconcile again: this run may have changed nothing that this controller watches, and it returns no RequeueAfter", w.site.D.Name)
	}
	note := "this is about a good run for a " + w.site.D.Name + " that is being deleted. It has to end like that, or closer to it"
	c.reach(at, clean, "that "+w.match.Decl.Name+" holds at the end", note)
	c.reach(at, negate(c.stays(c.Site)), "that the finalizer is off at the end", note)
}

// ---- Several runs, without having to say how many are left
//
// The match is about some things: an object for each item, or every object that is there. Those that
// aren't right yet are finitely many. No write of any run breaks one that is right, which staysRight
// makes sure of. If each run also makes one of them right, then there are fewer every time, and that
// can't go on for ever.
//
//	every write:  ∀ x, right x before → right x after
//	some write:   ∃ x, ¬ right x before ∧ right x after

// gain is a write of a good run, for looking at later.
type gain struct {
	before Ctx
	after  Value // the cluster
	field  int
	key    Value
}

// oneMore reports whether this good run made something right. The finalizer counts as well: once it's
// on, it stays.
func (c Ctx) oneMore(out []Value) bool {
	w := c.World
	if c.Start == nil {
		return false
	}
	if w.phase == alive && w.fin != nil {
		if was := c.stays(c.Start.Site); !c.proves(implies(was, c.stays(c.Site))) {
			return false
		} else if c.proves(both(negate(was), c.stays(c.Site))) {
			w.flags["keeps"] = true
			return true
		}
	}
	again := c.proves(c.again(out))
	for _, g := range c.Gains {
		b := g.before
		if !again && !b.noticed(g.field, g.key, b.Now) && !b.noticed(g.field, g.key, g.after) {
			continue
		}
		for _, t := range w.pieces.terms {
			if b.proves(both(negate(b.pieceAt(t, g.key, b.Site, b.Now)), b.pieceAt(t, g.key, b.Site, g.after))) {
				return true
			}
		}
	}
	return false
}

// noticed reports whether a change of this object wakes the controller. Owns only looks at the owner,
// of the object before the change and after it.
func (c Ctx) noticed(field int, key, all Value) bool {
	w := c.World
	m, elem := c.table(all, field)
	owns, watched := w.owned[elem.(VData).D.Name]
	return watched && (!owns || c.proves(both(prim("has", m, key, w.keyType), c.isControlled(prim("get", m, key, w.keyType), elem))))
}

// pieceAt is piece for one key, in place of the one that stands for any other.
func (c Ctx) pieceAt(t Term, key, site, all Value) Value {
	p := *c.World.pieces
	p.env = slices.Clone(p.env)
	for i, v := range p.env {
		if x, ok := v.(VVar); ok && x.Name == someKey {
			p.env[i] = c.wholeKey(key)
		}
	}
	w := *c.World
	w.pieces = &p
	c.World = &w
	return c.piece(t, site, all)
}

// staysRight makes sure that a write breaks nothing that was right, if that's what is counted.
func (c Ctx) staysRight(w change, old Ctx, site, all, site2, all2 Value, note string) {
	for _, t := range c.World.pieces.terms {
		in := c.assume(old.piece(t, site, all), true)
		if !in.proves(VLit{false}) {
			in.reach(w.at, in.piece(t, site2, all2), "that "+verbs[w.what]+" this "+w.ty.D.Name+" breaks nothing that was right already", note)
		}
	}
}

// ---- Things outside of the cluster
//
//	trusted pure func bucketGone(name string) bool
//	trusted func (b *Buckets) Create(ctx context.Context, name string) error ensures err != nil || !bucketGone(name)
//	trusted func (b *Buckets) Delete(ctx context.Context, name string) error ensures err != nil || bucketGone(name)
//
// For the checker, bucketGone(x) is a fact that doesn't change. So after a func that says that it's
// false, whatever was known about it before is forgotten.

// outsideFacts gives the trusted pure funcs that g's ensures are about, and whether it says that one of
// them is false.
func (ck *Checker) outsideFacts(g *Global) (names []string, makes bool) {
	about := func(e Expr) bool {
		call, ok := e.(*Call)
		if !ok {
			return false
		}
		id, ok := call.Fn.(*Ident)
		if !ok {
			return false
		}
		f := ck.Globals[id.Name]
		if f == nil || f.Decl == nil || f.Decl.Std || !f.Decl.Pure || f.Decl.Kind != "trusted" {
			return false
		}
		names = append(names, id.Name)
		return true
	}
	for _, e := range g.Decl.Ensures {
		visit(e, func(n any) {
			switch n := n.(type) {
			case *Not:
				makes = about(n.X) || makes
			case *Call:
				about(n)
			}
		})
	}
	return names, makes
}

// outside is for a call of g, before what it ensures is known.
func (c Ctx) outside(at token.Pos, g *Global) Ctx {
	if c.World == nil || g.Decl == nil || g.Decl.Std {
		return c
	}
	names, makes := c.outsideFacts(g)
	if makes {
		if c.careful() && !c.proves(c.stays(c.Site)) {
			fail(at, "%s may make something that has to be cleaned up, and the finalizer may not be on here. If somebody deletes the %s now, then nobody cleans up. Add the finalizer first, with an Update that works before this", g.Decl.Name, c.World.site.D.Name)
		}
		c.Undone = true
	}
	if !c.Undone {
		return c
	}
	return c.forgetOutside(names)
}

// outsideInLoop is outside for a loop, where a round comes after others.
func (c Ctx) outsideInLoop(s *For) Ctx {
	if c.World == nil {
		return c
	}
	var all []string
	visit(s, func(n any) {
		call, ok := n.(*Call)
		if !ok {
			return
		}
		name := ""
		switch f := call.Fn.(type) {
		case *Ident:
			name = f.Name
		case *Sel:
			name = f.Name
		}
		name = name[strings.LastIndex(name, ".")+1:]
		for full, g := range c.Globals {
			if g.Decl == nil || g.Decl.Std || full != name && !strings.HasSuffix(full, "."+name) {
				continue
			}
			if names, makes := c.outsideFacts(g); makes || g.Decl.Body != nil && c.writesCluster(g.Decl.Body, nil) {
				all = append(all, names...)
				c.Undone = true
				if !makes { // it may be anything
					all = c.allOutside()
				}
			}
		}
	})
	return c.forgetOutside(all)
}

// allOutside gives every trusted pure func of the package.
func (ck *Checker) allOutside() (names []string) {
	for name, g := range ck.Globals {
		if g.Decl != nil && !g.Decl.Std && g.Decl.Pure && g.Decl.Kind == "trusted" {
			names = append(names, name)
		}
	}
	return names
}

func (c Ctx) forgetOutside(names []string) Ctx {
	if len(names) == 0 {
		return c
	}
	facts := c.Facts
	c.Facts = nil
	for _, f := range facts {
		if slices.ContainsFunc(names, func(n string) bool { return opInside(f.V, opaque+n) }) {
			f = Fact{V: VLit{true}, Is: true}
		}
		c.Facts = append(c.Facts, f)
	}
	return c
}

// opInside is mentions, also inside of funcs and of what an operation is about.
func opInside(v Value, op string) bool {
	any := func(vs ...Value) bool {
		return slices.ContainsFunc(vs, func(v Value) bool { return opInside(v, op) })
	}
	switch v := v.(type) {
	case VPrim:
		return v.Op == op || any(v.Args...)
	case VIf:
		return any(v.Cond, v.Then, v.Else)
	case VCon:
		return any(v.Args...)
	case VElim:
		return any(v.X)
	case VApp:
		return any(v.Fn, v.Arg)
	case VLam:
		return any(v.Body(VVar{1 << 30, v.Name}))
	case VLoop:
		return any(v.Args...) || any(v.Step)
	}
	return false
}

// worksOutside says that nothing fails in a good run, and that goes for trusted funcs that take a
// context as well.
func (c Ctx) worksOutside(g *Global, params []Local, out, types []Value) Ctx {
	w := c.World
	if w == nil || !w.good || w.phase == careful || g.Decl == nil || g.Decl.Std || len(out) == 0 {
		return c
	}
	if names, _ := c.outsideFacts(g); g.Decl.Kind != "trusted" && len(names) == 0 {
		return c
	}
	n := len(out) - 1
	if typeName(types[n]) != "error" || !slices.ContainsFunc(params, func(p Local) bool { return typeName(p.Type) == "context.Context" }) {
		return c
	}
	return c.assume(prim("same", out[n], null(types[n])), true)
}

// ---- Careful runs

// askCareful sends w, which may fail, and then it may have worked anyway.
func (c Ctx) askCareful(w change, errType Value, then func(c Ctx, err, left Value) Term) Term {
	c.Twice = true
	c = c.assume(c.safe(), true)
	old := c
	d := c
	// If it sends a version, then it only works for what it read.
	if v, t := part(w.obj, w.ty, "ObjectMeta", "ResourceVersion"); v != nil && w.base == nil && w.what != "Create" && w.what != "Delete" && w.what != "DeleteAllOf" && !w.apply {
		for _, s := range c.Seen {
			if !equal(c.level(), v, s.version) && !c.proves(sameKey(t, v, s.version)) {
				continue
			}
			if w.field < 0 {
				before := d.Site
				d.Site = s.obj
				same := func(a, b Value) {
					d = d.assume(either(both(a, b), both(negate(a), negate(b))), true)
				}
				same(d.stays(before), d.stays(d.Site))
				same(deleted(before, w.ty), deleted(d.Site, w.ty))
				d = d.assume(d.safe(), true)
			} else {
				m, _ := d.table(d.Now, w.field)
				d = d.assume(prim("has", m, w.key, c.World.keyType), true)
				d.Now = with(d.Now, c.World.all, prim("put", m, w.key, s.obj, c.World.keyType), c.World.all.D.Names[w.field])
			}
			break
		}
	}
	from := d
	d, site, all, left, no := d.serve(w, d.Site, d.Now)
	for _, r := range no {
		d = d.assume(r.unless, true)
	}
	if w.what == "Delete" { // with a finalizer of its own, it stays for a while
		m, _ := d.table(from.Now, w.field)
		c2, v := d.unknownPart(prim("get", m, w.key, c.World.keyType), w.ty, "(deleted at)", "ObjectMeta", "DeletionTimestamp")
		d = c2.assume(deleted(v, w.ty), true).hidden("(it has a finalizer)", vBool)
		d.Lingers = append(slices.Clip(d.Lingers), linger{d.Env[d.level()-1], w.ty.D.Name})
		stays := with(all, c.World.all, prim("put", m, w.key, v, c.World.keyType), c.World.all.D.Names[w.field])
		all = d.eitherCluster(d.Env[d.level()-1], stays, all)
	}
	d.Site, d.Now = site, all
	if !d.proves(VLit{false}) {
		if w.field < 0 && !d.proves(implies(from.stays(from.Site), d.stays(d.Site))) {
			if !from.proves(deleted(from.Site, w.ty)) {
				c.World.flags["takes it off early"] = true
			}
			c.TookOff, d.TookOff, old.TookOff = true, true, true
		}
		d.staysSafe(w)
		if (c.World.flags["another run"] || c.World.flags["closer while deleting"]) && !c.readAlive() {
			in := d.assume(deleted(from.Site, c.World.site), true)
			in.staysRight(w, from, from.Site, from.Now, site, all, "this is about a run for a "+c.World.site.D.Name+" that is being deleted, and it may have read an old state")
		}
		then(d, null(errType), left)
	}
	// It failed. If nobody knows whether it worked, then it's one or the other.
	bad := old
	if !d.proves(VLit{false}) {
		bad = d.hidden("(it worked)", vBool)
		worked := bad.Env[bad.level()-1]
		bad.Now = bad.eitherCluster(worked, d.Now, old.Now)
		bad.Site = bad.oneOf(worked, d.Site, old.Site, c.World.site)
		// What was found out about the case that it worked doesn't hold in the other one.
		bad.Facts = nil
		for i, f := range d.Facts {
			if i < len(old.Facts) {
				bad = bad.assume(f.V, f.Is)
			} else {
				bad = bad.assume(either(negate(worked), either(both(VLit{f.Is}, f.V), both(VLit{!f.Is}, negate(f.V)))), true)
			}
		}
	}
	bad = bad.hidden("err", errType)
	err := bad.Env[bad.level()-1]
	bad = bad.assume(prim("same", err, null(errType)), false)
	if w.what == "Delete" {
		m, _ := bad.table(bad.Now, w.field)
		bad = bad.assume(either(negate(bad.errorOf("IsNotFound", err)), negate(prim("has", m, w.key, c.World.keyType))), true)
	}
	return then(bad, err, w.obj)
}

// asksServer reports whether a call reads from the server and not from a cache: r.APIReader.Get(...),
// if that field is only ever set to mgr.GetAPIReader().
func (c Ctx) asksServer(e *Call) bool {
	sel, ok := e.Fn.(*Sel)
	if !ok {
		return false
	}
	name := ""
	switch x := sel.X.(type) {
	case *Sel:
		name = x.Name
	case *Call:
		s, ok := x.Fn.(*Sel)
		return ok && s.Name == "GetAPIReader"
	}
	yes, no := false, name == ""
	set := func(field string, v Expr) {
		if field != name {
			return
		}
		if call, ok := v.(*Call); ok {
			if s, ok := call.Fn.(*Sel); ok && s.Name == "GetAPIReader" {
				yes = true
				return
			}
		}
		no = true
	}
	for _, d := range c.Decls {
		if d.Std || d.Body == nil {
			continue
		}
		visit(d.Body, func(n any) {
			switch n := n.(type) {
			case *StructLit:
				for i, f := range n.Names {
					set(f.Name, n.Values[i])
				}
				for _, v := range n.Values { // without names, nobody sees which field gets the cache
					call, ok := v.(*Call)
					if !ok || len(n.Names) > 0 {
						continue
					}
					if s, ok := call.Fn.(*Sel); ok && s.Name == "GetClient" {
						no = true
					}
				}
			case *Store:
				if s, ok := n.Place.(*Sel); ok {
					set(s.Name, n.Value)
				}
			}
		})
	}
	return yes && !no
}

// readAlive reports whether this run has seen the object before somebody deleted it. That stops, because
// the cache doesn't go back.
func (c Ctx) readAlive() bool {
	return slices.ContainsFunc(c.Seen, func(s seen) bool { return s.field == -1 && c.proves(negate(deleted(s.obj, c.World.site))) })
}

// withoutAll is what is left after DeleteAllOf. What the options don't ask for stays as it is.
func (c Ctx) withoutAll(w change, all Value) (Ctx, Value) {
	d, key := c.World.all, c.World.keyType
	was, _ := c.table(all, w.field)
	c = c.hidden("(what DeleteAllOf leaves)", eval(d.Args, d.D.Cons[0].Fields[w.field]))
	now := c.Env[c.level()-1]
	over := func(m Value, says func(k Value) Value) {
		c = c.assume(VPrim{Op: "every", Args: []Value{m, VLam{"key", func(k Value) Value {
			return VLam{"object", func(Value) Value { return says(c.wholeKey(k)) }}
		}}, key, VLit{true}}}, true)
	}
	same := func(k Value) Value { return prim("same", prim("get", now, k, key), prim("get", was, k, key)) }
	asked := func(k Value) Value {
		if w.asked == nil {
			return VLit{false}
		}
		return w.asked(c.calledBy(prim("get", was, k, key), k, w.ty))
	}
	over(now, func(k Value) Value { // it was there before
		left := both(negate(asked(k)), same(k))
		if c.careful() { // with a finalizer of its own, it stays for a while
			left = either(left, both(asked(k), deleted(prim("get", now, k, key), w.ty)))
			if w.asked == nil {
				left = either(left, deleted(prim("get", now, k, key), w.ty))
			}
		}
		return both(prim("has", was, k, key), left)
	})
	if w.asked != nil {
		over(was, func(k Value) Value { return either(asked(k), both(prim("has", now, k, key), same(k))) })
	}
	return c, with(all, d, now, d.D.Names[w.field])
}

// eitherCluster is a or b, table by table.
func (c Ctx) eitherCluster(cond, a, b Value) Value { return c.oneOf(cond, a, b, c.World.all) }

func (c Ctx) oneOf(cond, a, b, ty Value) Value {
	if equal(c.level(), a, b) {
		return a
	}
	d, ok := ty.(VData)
	if !ok || !d.D.Struct {
		return fieldIf(cond, a, b, ty)
	}
	con := VCon{C: d.D.Cons[0], Params: d.Args}
	for i, f := range d.D.Cons[0].Fields {
		con.Args = append(con.Args, c.oneOf(cond, structField(d.D, d.Args, i, a), structField(d.D, d.Args, i, b), eval(d.Args, f)))
	}
	return con
}

// linger is an object that Delete worked for. It may have a finalizer of its own, and then it's still there.
type linger struct {
	stays Value
	kind  string
}

// staysSafe makes sure that everything is clean, unless the finalizer is on.
func (c Ctx) staysSafe(w change) {
	c = c.assume(c.stays(c.Site), false)
	if c.proves(VLit{false}) {
		return
	}
	name := c.World.match.Decl.Name
	if goal := c.matches(c.Site, c.Now); len(c.Lingers) > 0 && !c.proves(goal) {
		gone := c
		for _, l := range c.Lingers {
			gone = gone.assume(l.stays, false)
		}
		if kind := shortName(c.Lingers[len(c.Lingers)-1].kind); gone.proves(goal) {
			fail(w.at, "%s may not hold yet when this takes the finalizer off. The %s that was deleted can have a finalizer of its own, and then it's still there, with a DeletionTimestamp. Either that's good enough, and then %s has to say so, as in  !ok || x.DeletionTimestamp != nil . Or wait: ask the server whether it's gone, with a Get from mgr.GetAPIReader(), and return a RequeueAfter if it isn't",
				name, kind, name)
		}
	}
	if w.field < 0 {
		c.reach(w.at, c.matches(c.Site, c.Now), "that "+name+" holds when this takes the finalizer off",
			"after this, the "+c.World.site.D.Name+" may be gone, and nobody cleans up. An object that Delete was called for can still be there, with a DeletionTimestamp, and Get and List read from a cache that may be behind")
		return
	}
	c.reach(w.at, c.matches(c.Site, c.Now), "that "+name+" still holds after "+verbs[w.what]+" this "+w.ty.D.Name,
		"the finalizer may not be on here. If somebody deletes the "+c.World.site.D.Name+" now, then nobody cleans up. Add it with an Update that works before this")
}

// read says what the server has, if this is what a careful run got from the cache.
func (c Ctx) read(v Value) Ctx {
	w := c.World
	if v == nil {
		return c
	}
	c = c.assume(implies(deleted(v, w.site), deleted(c.Site, w.site)), true)
	if !c.TookOff && !w.flags["takes it off early"] {
		// Only this controller takes it off, and only if it has seen that somebody deleted the object.
		// The cache doesn't go back to what was before that.
		c = c.assume(implies(both(negate(deleted(v, w.site)), c.stays(v)), c.stays(c.Site)), true)
	}
	return c
}

var verbs = map[string]string{"Create": "creating", "Update": "updating", "Status": "updating the status of", "Delete": "deleting", "DeleteAllOf": "deleting all of"}
