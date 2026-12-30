package main

// settles.go: controllers that get there, and stay there.
//
//	checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error)
//		settles upToDate
//
// This is eventually stable reconciliation, from Anvil (Sun and others, OSDI 2024): if from some
// time on nobody changes what is asked for, then from some time on the cluster matches it.
//
//	□ desired ⇝ □ matches
//
// Nothing here knows about time. A Reconcile starts from nothing, so a crash is a run that stops
// early, and the proof has two parts, each about a single run. The body is checked once for each:
//
//	good runs    start anywhere, nobody interferes, no request fails, and what they read is
//	             what there is. At the end, the cluster matches.
//	any run      may read what is old, may fail and may stop. If the cluster matches, then it
//	             still does after each single write.
//
// Failures and changes by others stop at some time (that's assumed), and something wakes the
// controller for everything that it reads (that's checked, in wakes). So there is a good run after
// that. It ends in a match, and nothing breaks that again.
//
// If one run isn't enough, decreases n says how far there is to go. A good run then ends in a
// match or closer to it, and no write ever makes n larger.
//
// The API server is a value next to the memory that a func holds: Now is what the user's Cluster
// struct says is there, and Site is the object that the controller is for.

import (
	"go/token"
	"regexp"
	"slices"
	"strings"
)

const (
	clientPath     = "sigs.k8s.io/controller-runtime/pkg/client"
	utilPath       = "sigs.k8s.io/controller-runtime/pkg/controller/controllerutil"
	ctrlPath       = "sigs.k8s.io/controller-runtime"
	errorsPath     = "k8s.io/apimachinery/pkg/api/errors"
	metaPath       = "k8s.io/apimachinery/pkg/apis/meta/v1"
	retryPath      = "k8s.io/client-go/util/retry"
	conversionPath = "k8s.io/apimachinery/pkg/conversion"
	reconcilePath  = "sigs.k8s.io/controller-runtime/pkg/reconcile"
)

// world is what both checks of a Reconcile know from the start.
type world struct {
	good    bool // nothing fails, and what is read is up to date
	decl    *Decl
	match   *Global // func(site S, c Cluster) bool
	less    *Global // func(site S, c Cluster) int, or nil
	site    VData   // S
	all     VData   // Cluster
	key     Value   // which S the request is for, and its type
	keyType VData
	desired Value                   // an S, for what doesn't change
	before  Value                   // less, at the start of a good run
	pieces  *pieces                 // the match, see children.go
	fixed   Value                   // in any run: the cluster after the last change by others, for what never changes after that
	did     map[int]map[string]bool // what this controller does to each kind
	alone   bool                    // the site is of a kind that has no namespaces
	reads   map[string]token.Pos
	phase   phase             // see finalizes.go
	fin     Value             // the finalizer, if the contract has a finalizes
	clean   bool              // while deleting: it's clean already, so this run has to take the finalizer off
	flags   map[string]bool   // what a check found out that others have to look at
	wakes   map[string]waking // who is called when one of these changes
}

// Cluster is the part of a Ctx that is about the API server.
type Cluster struct {
	World     *world
	Now, Site Value    // only in a good run, or a careful one: what there is
	Start     *Cluster // and what that was in the beginning
	Lingers   []linger // what was deleted, but may still be there
	Undone    bool     // it called a func that makes something outside of the cluster
	TookOff   bool     // it may have taken the finalizer off
	Wrote     bool     // and whether this one wrote something that wakes the controller again
	Gains     []gain   // what it wrote, one by one
	Comes     bool     // in any run: it deleted something, and the controller is called when that is gone. Or all is done
	Woke      bool     // and made or deleted an object that certainly does
	Kept      bool     // in a func that is called later
	Seen      []seen   // in any run: what was read
	Asked     []used   // which objects of others it looked at
	Nested    int      // how many funcs of the package are being gone through
	Failures  []failure
	Patches   []patch
	Collects  *collected // in any run: the errors of the loop around this, see children.go
	Listed    []listing
	Where     []Value // for each list: at which index it has the object that was picked, see children.go
	Early     bool    // in any run: it made an object that nobody deletes, so that's never the last run
	Live      bool    // the read that comes next asks the server, and not the cache
	Terminal  bool    // whether it made a TerminalError, because nobody tries again after one
	Retries   bool    // in a func that is called again if it fails
	Args      []Value
	ArgHeld   []cell // what was held when the last call began
}

// seen is what an object was when it was read. Its version says so: the server only takes an
// update if that is still the current one.
type seen struct {
	version, obj, key Value
	field             int
}

// failure is an error from the server, in any run. If it isn't nil, then somebody has to try again.
type failure struct {
	err Value
	at  token.Pos
	ok  []string // these say that the run read something old, and then the new state wakes it
}

// patch is what client.MergeFrom(base) gave.
type patch struct{ val, base Value }

type used struct {
	field int
	key   Value
	at    token.Pos
}

// ---- Declarations

func (ck *Checker) settles(d *Decl, c Ctx, names []string, want Value, types []Value) {
	at := d.Settles.Pos()
	if len(d.TParams) > 0 {
		fail(at, "a func with type parameters can't settle anything for now")
	}
	w := &world{decl: d, did: map[int]map[string]bool{}, flags: map[string]bool{}, reads: map[string]token.Pos{}, wakes: map[string]waking{}}
	w.match = ck.says(d.Settles, "bool")
	if d.Decreases != nil {
		w.less = ck.says(d.Decreases, "int")
	}
	params, _ := signature(w.match.Type, 2)
	ok := false
	if w.site, ok = params[0].(VData); !ok || !w.site.D.Struct || w.site.D.field("ObjectMeta") < 0 {
		fail(at, "the first parameter has to be the object that this controller is for, such as api.Website")
	}
	if w.all, ok = params[1].(VData); !ok || !w.all.D.Struct {
		fail(at, "the second parameter has to be a struct of maps, for what is in the cluster, as in  pure type Cluster struct { Deployments map[types.NamespacedName]appsv1.Deployment }")
	}
	if w.less != nil && !equal(0, w.less.Type.(VPi).Dom, params[0]) {
		fail(d.Decreases.Pos(), "this has to have the same parameters as what is settled")
	}
	for i, f := range w.all.D.Names {
		m, ok := eval(w.all.Args, w.all.D.Cons[0].Fields[i]).(VPrim)
		if !ok || m.Op != "map" {
			fail(at, "%s.%s has to be a map from types.NamespacedName to the objects of one kind", w.all.D.Name, f)
		}
		k, ok1 := m.Args[0].(VData)
		v, ok2 := m.Args[1].(VData)
		if !ok1 || !k.D.Struct || k.D.field("Namespace") < 0 || k.D.field("Name") < 0 || !ok2 || v.D.field("ObjectMeta") < 0 {
			fail(at, "%s.%s has to be a map from types.NamespacedName to the objects of one kind", w.all.D.Name, f)
		}
		if v.D == w.site.D {
			fail(at, "%s is what this controller is for, so it's the first parameter already", v.D.Name)
		}
		for j := range i {
			if o := eval(w.all.Args, w.all.D.Cons[0].Fields[j]).(VPrim).Args[1].(VData); o.D == v.D {
				fail(at, "%s and %s are maps of the same kind", w.all.D.Names[j], f)
			}
		}
	}
	for i, l := range c.Locals {
		if t, ok := l.Type.(VData); ok && t.D.Struct && t.D.field("NamespacedName") >= 0 {
			w.key, w.keyType = structField(t.D, t.Args, t.D.field("NamespacedName"), c.Env[i]), t
			w.keyType, ok = eval(t.Args, t.D.Cons[0].Fields[t.D.field("NamespacedName")]).(VData)
			if !ok {
				w.key = nil
			}
		}
	}
	if w.key == nil {
		fail(at, "only a func with a ctrl.Request can settle something, because that says which %s it is for", w.site.D.Name)
	}
	var clean *Global
	if d.Finalizes != nil {
		clean = ck.says(d.Finalizes, "bool")
		if !equal(0, clean.Type.(VPi).Dom, params[0]) {
			fail(d.Finalizes.Pos(), "this has to have the same parameters as what is settled")
		}
		w.fin = ck.finalizer(d.Finalizes.Pos())
	}
	w.alone = ck.markedAbove(w.site.D.Name, "scope=Cluster", "genclient:nonNamespaced")
	ck.wakes(w, at)
	logs := ck.Logs[d.Name]
	defer func() { ck.Logs[d.Name] = logs }()
	check := func(good bool) {
		fuel = 100000
		run := *w
		run.good = good
		in := c
		in.Facts = ck.Axioms
		in.World = &run
		ck.bodyOf(d, in, names, want, types)
	}
	check(true)
	// Any run relies on what the controller never does. If it finds more of that, then start again.
	for known := -1; known != w.deeds(); {
		known = w.deeds()
		check(false)
	}
	if clean != nil {
		w.match, w.less = clean, nil
		w.phase = deleting
		check(true)
		if w.flags["another run"] {
			w.clean = true
			check(true)
			w.clean = false
		}
		w.phase = careful
		for known := -1; known != w.deeds(); {
			known = w.deeds()
			check(true)
		}
		w.phase = deleting
		for known := -1; known != w.deeds(); { // if something fails, somebody has to try again
			known = w.deeds()
			check(false)
		}
	}
	ck.allWatched(w)
}

func (w *world) deeds() (n int) {
	for _, m := range w.did {
		n += len(m)
	}
	return n + len(w.flags)
}

// Others stop changing things at some time, and then the caches catch up. After that, a kind that
// this controller never writes is always the same, and everything that it reads of it is up to date.
func (w *world) neverWrites(field int) bool { return len(w.did[field]) == 0 }

// The same goes for the status, if it only writes the rest. It has to leave the objects there too,
// because a new one has a new status.
func (w *world) neverReports(field int) bool {
	for what := range w.did[field] {
		if what != "Create" && what != "Update" && what != "Patch" {
			return false
		}
	}
	return true
}

// says finds the pure func that settles or decreases names.
func (ck *Checker) says(e Expr, result string) *Global {
	id, ok := e.(*Ident)
	var g *Global
	if ok {
		g = ck.Globals[id.Name]
	}
	if g == nil || g.Val == nil || g.checked() || g.Arity != 2 || len(g.Kinds) > 0 {
		fail(e.Pos(), "this has to be the name of a pure func(site S, c Cluster) %s, or of a proof with these parameters", result)
	}
	if _, outs := signature(g.Type, 2); len(outs) != 1 || !equal(0, outs[0], prim(result)) {
		fail(e.Pos(), "%s has to give a %s", id.Name, result)
	}
	return g
}

// begin sets up the cluster for one check of the body.
func (c Ctx) begin() Ctx {
	w := *c.World
	c.World = &w
	c = c.hidden("("+strings.ToLower(shortName(w.site.D.Name))+")", w.site)
	w.desired = c.Env[c.level()-1]
	for _, n := range []string{"Name", "Namespace"} {
		k := structField(w.keyType.D, w.keyType.Args, w.keyType.D.field(n), w.key)
		w.desired = with(w.desired, w.site, k, "ObjectMeta", n)
	}
	if v, ty := part(w.desired, w.site, "ObjectMeta", "DeletionTimestamp"); v != nil && w.phase == deleting {
		c = c.assume(deleted(w.desired, w.site), true)
	} else if v != nil && w.phase == alive {
		w.desired = with(w.desired, w.site, null(ty), "ObjectMeta", "DeletionTimestamp")
	}
	c = c.hasVersion(w.desired, w.site)
	if ns, t := part(w.desired, w.site, "ObjectMeta", "Namespace"); ns != nil {
		c = c.assume(sameKey(t, ns, VLit{""}), w.alone)
	}
	c = c.pick()
	if !w.good {
		c = c.hidden("(the cluster)", w.all)
		w.fixed = c.Env[c.level()-1]
		return c
	}
	c.Site = w.desired
	c = c.hidden("(the cluster)", w.all)
	c.Now = c.Env[c.level()-1]
	if w.less != nil {
		w.before = c.howFar(c.Site, c.Now)
	}
	if w.phase == careful {
		c, c.Site = c.anySite()
	}
	if w.phase != alive {
		c = c.assume(c.safe(), true)
	}
	if w.clean {
		c = c.assume(c.matches(c.Site, c.Now), true)
		c = c.assume(apply(apply(w.match.Val, c.Site), c.Now), true) // not only for what was picked
	}
	start := c.Cluster
	c.Start = &start
	return c
}

// anySite is the object as it may be at some time: only what is asked for stays the same.
func (c Ctx) anySite() (Ctx, Value) {
	w := c.World
	c = c.hidden("(some "+strings.ToLower(shortName(w.site.D.Name))+")", w.site)
	v := c.Env[c.level()-1]
	for _, path := range [][]string{{"Spec"}, {"ObjectMeta", "Name"}, {"ObjectMeta", "Namespace"}, {"ObjectMeta", "UID"}, {"ObjectMeta", "Generation"}, {"ObjectMeta", "DeletionTimestamp"}} {
		if w.phase == careful && path[len(path)-1] == "DeletionTimestamp" {
			continue
		}
		if x, _ := part(w.desired, w.site, path...); x != nil {
			v = with(v, w.site, x, path...)
		}
	}
	return c.hasVersion(v, w.site), v
}

func (c Ctx) anyCluster(name string) (Ctx, Value) {
	c = c.hidden(name, c.World.all)
	return c, c.Env[c.level()-1]
}

// forgetCluster is for a loop that may write. It says what surely stays, because every round that
// writes it ends the loop.
func (c Ctx) forgetCluster(site, all bool) Ctx {
	if c.World == nil || !c.World.good {
		return c
	}
	if !site {
		c, c.Site = c.anySite()
	}
	if !all {
		c, c.Now = c.anyCluster("(the cluster in the loop)")
	}
	if c.careful() && !(site && all) {
		c = c.assume(c.safe(), true)
	}
	if all {
		return c
	}
	c.Asked = append(c.Asked[:len(c.Asked):len(c.Asked)], used{field: -1})
	return c
}

// ---- Objects

// part is the field of v at a path, and its type. v is nil if there is no such field, or if
// nothing mentions it.
func part(v, ty Value, path ...string) (Value, Value) {
	for _, name := range path {
		d, ok := ty.(VData)
		if !ok || !d.D.Struct {
			return nil, nil
		}
		k := d.D.field(name)
		if k < 0 {
			return nil, nil
		}
		v, ty = structField(d.D, d.Args, k, v), eval(d.Args, d.D.Cons[0].Fields[k])
	}
	return v, ty
}

// with is v with x at a path.
func with(v, ty, x Value, path ...string) Value {
	if len(path) == 0 {
		return x
	}
	d := ty.(VData)
	k := d.D.field(path[0])
	if k < 0 {
		return v
	}
	con := VCon{C: d.D.Cons[0], Params: d.Args}
	for i := range d.D.Names {
		f := structField(d.D, d.Args, i, v)
		if i == k {
			f = with(f, eval(d.Args, d.D.Cons[0].Fields[i]), x, path[1:]...)
		}
		con.Args = append(con.Args, f)
	}
	return con
}

// unknownPart gives v something unknown at a path.
func (c Ctx) unknownPart(v, ty Value, name string, path ...string) (Ctx, Value) {
	_, t := part(v, ty, path...)
	if t == nil {
		return c, v
	}
	c = c.hidden(name, t)
	return c, with(v, ty, c.Env[c.level()-1], path...)
}

func (c Ctx) keyOf(v, ty Value) Value {
	k := c.World.keyType
	con := VCon{C: k.D.Cons[0], Params: k.Args}
	for _, n := range k.D.Names {
		x, _ := part(v, ty, "ObjectMeta", n)
		con.Args = append(con.Args, x)
	}
	return con
}

// wholeKey is k with all of its fields, so that two keys look the same if they are.
func (c Ctx) wholeKey(k Value) Value {
	t := c.World.keyType
	con := VCon{C: t.D.Cons[0], Params: t.Args}
	for i := range t.D.Names {
		con.Args = append(con.Args, structField(t.D, t.Args, i, k))
	}
	return con
}

func (c Ctx) isKey(k Value) Value { return sameKey(c.World.keyType, k, c.World.key) }

// hasVersion says that v came from the server.
func (c Ctx) hasVersion(v, ty Value) Ctx {
	for _, n := range []string{"ResourceVersion", "Name", "UID"} {
		if x, t := part(v, ty, "ObjectMeta", n); x != nil {
			c = c.assume(sameKey(t, x, VLit{""}), false)
		}
	}
	return c
}

func (c Ctx) copy(v, ty Value) Value {
	c.Cells++
	return copyOf(v, VLit{int64(c.Cells)}, ty)
}

func (c Ctx) howFar(site, all Value) Value {
	w := c.World
	return apply(apply(w.less.Val, c.copy(site, w.site)), c.copy(all, w.all))
}

// controlled says that these owner references have the one with this UID as the controller.
func controlled(refs, uid Value) Value {
	if v, ok := refs.(VIf); ok {
		return choose(v.Cond, func() Value { return controlled(v.Then, uid) }, func() Value { return controlled(v.Else, uid) })
	}
	if x, ok := isCopy(refs); ok {
		refs = x.Args[0]
	}
	return prim(opaque+"controlled by", refs, uid)
}

func (c Ctx) isControlled(v, ty Value) Value {
	refs, _ := part(v, ty, "ObjectMeta", "OwnerReferences")
	uid, _ := part(c.World.desired, c.World.site, "ObjectMeta", "UID")
	if refs == nil || uid == nil {
		return VLit{false}
	}
	return controlled(refs, uid)
}

// ---- What the server does

// change is a request that changes something. It gives the state after it, and when the server
// accepts it. If it doesn't, the error is of one of these kinds.
type change struct {
	what     string // Create, Update, Status or Delete
	field    int    // which map of the cluster, or -1 for the object that the controller is for
	obj, key Value
	base     Value               // if it's a patch, then only what differs from this is changed
	asked    func(v Value) Value // for DeleteAllOf: which objects it is about, or nil if that isn't known
	apply    bool                // server-side apply: it's made if it isn't there, and only what the object has is changed
	ty       VData
	at       token.Pos
}

// a refusal is a reason why the server doesn't do it.
type refusal struct {
	unless Value
	kind   string
}

func (c Ctx) table(all Value, field int) (m, elem Value) {
	d := c.World.all
	return structField(d.D, d.Args, field, all), eval(d.Args, d.D.Cons[0].Fields[field]).(VPrim).Args[1]
}

// serve works out what w does to a cluster. left is what obj is after it.
func (c Ctx) serve(w change, site, all Value) (out Ctx, site2, all2, left Value, no []refusal) {
	if w.what == "DeleteAllOf" {
		c, all = c.withoutAll(w, all)
		return c, site, all, w.obj, nil
	}
	key := c.World.keyType
	var m, old Value
	if w.field >= 0 {
		m, _ = c.table(all, w.field)
		old = prim("get", m, w.key, key)
		has := prim("has", m, w.key, key)
		if w.what == "Create" {
			no = append(no, refusal{negate(has), "IsAlreadyExists"})
		} else if !w.apply {
			no = append(no, refusal{has, "IsNotFound"})
		}
	} else {
		old = site
	}
	if w.base != nil {
		c, w.obj = c.merge(old, w.base, w.obj, w.ty)
		w.obj = with(w.obj, w.ty, VLit{""}, "ObjectMeta", "ResourceVersion")
	}
	if w.apply {
		c, w.obj = c.applied(w.obj, w.ty)
		var fresh Value
		c, fresh = c.found(w.key, w.ty)
		if x, t := part(fresh, w.ty, "ObjectMeta", "DeletionTimestamp"); x != nil {
			fresh = with(fresh, w.ty, null(t), "ObjectMeta", "DeletionTimestamp")
		}
		m, _ := c.table(all, w.field)
		has := prim("has", m, w.key, key)
		for _, path := range [][]string{{"Status"}, {"ObjectMeta", "UID"}, {"ObjectMeta", "DeletionTimestamp"}} { // these are its own if it's new
			if x, t := part(old, w.ty, path...); x != nil {
				y, _ := part(fresh, w.ty, path...)
				old = with(old, w.ty, fieldIf(has, x, y, t), path...)
			}
		}
	}
	put := func(v Value) {
		if w.field < 0 {
			site = v
			return
		}
		d := c.World.all
		if v == nil {
			m = prim("del", m, w.key, key)
		} else {
			m = prim("put", m, w.key, v, key)
		}
		all = with(all, d, m, d.D.Names[w.field])
	}
	if w.what == "Update" || w.what == "Status" { // an object without a version is taken as it is
		if v, t := part(w.obj, w.ty, "ObjectMeta", "ResourceVersion"); v != nil {
			now, _ := part(old, w.ty, "ObjectMeta", "ResourceVersion")
			no = append(no, refusal{either(sameKey(t, v, VLit{""}), sameKey(t, v, now)), "IsConflict"})
		}
	}
	v := original(w.obj)
	switch w.what {
	case "Create":
		c, v = c.unknownPart(v, w.ty, "(new UID)", "ObjectMeta", "UID")
		c, v = c.unknownPart(v, w.ty, "(new status)", "Status")
	case "Update": // the status is left out, if there's a subresource for it
		for _, path := range [][]string{{"ObjectMeta", "UID"}, {"ObjectMeta", "DeletionTimestamp"}} {
			if x, _ := part(old, w.ty, path...); x != nil {
				v = with(v, w.ty, x, path...)
			}
		}
		if s, t := part(old, w.ty, "Status"); s != nil {
			c = c.hidden("(Update takes the status)", vBool)
			takes := c.Env[c.level()-1]
			mine, _ := part(v, w.ty, "Status")
			if !equal(c.level(), s, mine) {
				v = with(v, w.ty, fieldIf(takes, mine, s, t), "Status")
			}
		}
	case "Status":
		s, _ := part(v, w.ty, "Status")
		v = old
		if s != nil {
			v = with(v, w.ty, s, "Status")
		}
	case "Delete":
		put(nil)
		return c, site, all, w.obj, no
	}
	if w.field >= 0 && w.key != nil {
		for _, n := range []string{"Name", "Namespace"} {
			k := structField(key.D, key.Args, key.D.field(n), w.key)
			v = with(v, w.ty, k, "ObjectMeta", n)
		}
	}
	c, v = c.unknownPart(v, w.ty, "(new version)", "ObjectMeta", "ResourceVersion")
	c = c.hasVersion(v, w.ty)
	if w.field >= 0 { // the other one keeps its Spec
		c, v = c.unknownPart(v, w.ty, "(new generation)", "ObjectMeta", "Generation")
	}
	put(v)
	return c, site, all, c.copy(v, w.ty), no
}

// merge is what a merge patch makes of old: what is the same in base and obj stays as it was.
func (c Ctx) merge(old, base, obj, ty Value) (Ctx, Value) {
	old, base, obj = original(old), original(base), original(obj)
	switch {
	case equal(c.level(), base, obj):
		return c, old
	case equal(c.level(), base, old):
		return c, obj
	}
	pick := func(same Value) (Ctx, Value) { return c, fieldIf(same, old, obj, ty) }
	switch t := ty.(type) {
	case VData:
		if !t.D.Struct {
			return pick(sameKey(ty, base, obj))
		}
		con := VCon{C: t.D.Cons[0], Params: t.Args}
		for i, f := range t.D.Cons[0].Fields {
			var v Value
			c, v = c.merge(structField(t.D, t.Args, i, old), structField(t.D, t.Args, i, base), structField(t.D, t.Args, i, obj), eval(t.Args, f))
			con.Args = append(con.Args, v)
		}
		return c, con
	case VPrim:
		if simple(t) {
			return pick(sameKey(ty, base, obj))
		}
		if t.Op == fixedPtr && simple(t.Args[0]) {
			no1, no2 := prim("same", base, null(ty)), prim("same", obj, null(ty))
			return pick(either(both(no1, no2), both(negate(no1), negate(no2), sameKey(t.Args[0], frozenValue(base), frozenValue(obj)))))
		}
		if t.Op == "[]" { // all of it, or nothing
			if same := c.samePatch(base, obj); same != nil {
				return pick(same)
			}
			c = c.hidden("(the patch has it)", vBool)
			return pick(c.Env[c.level()-1])
		}
	}
	c = c.hidden("(patched)", ty)
	return c, c.Env[c.level()-1]
}

func simple(ty Value) bool {
	t, ok := ty.(VPrim)
	return ok && (isNum(t) || t.Op == "string" || t.Op == "bool")
}

func unboxed(v Value) (Value, bool) {
	b, ok := v.(VPrim)
	if !ok || b.Op != "boxed" {
		return nil, false
	}
	return b.Args[1], true
}

// deepSame is what is so if equality.Semantic.DeepEqual(a, b). It leaves out what isn't simple.
func (c Ctx) deepSame(a, b, ty Value) Value {
	yes := Value(VLit{true})
	if equal(c.level(), a, b) {
		return yes
	}
	switch t := ty.(type) {
	case VData:
		if !t.D.Struct || strings.HasSuffix(t.D.Name, ".Quantity") || strings.HasSuffix(t.D.Name, "Time") {
			return yes // some types have an equality of their own
		}
		all := []Value{yes}
		for i, f := range t.D.Cons[0].Fields {
			all = append(all, c.deepSame(structField(t.D, t.Args, i, a), structField(t.D, t.Args, i, b), eval(t.Args, f)))
		}
		return both(all...)
	case VPrim:
		switch {
		case simple(t):
			return sameKey(ty, a, b)
		case t.Op == fixedPtr:
			noA, noB := prim("same", a, null(ty)), prim("same", b, null(ty))
			same := both(negate(noA), negate(noB), c.deepSame(frozenValue(a), frozenValue(b), t.Args[0]))
			if c.proves(negate(noA)) || c.proves(negate(noB)) {
				return same
			}
			return either(both(noA, noB), same)
		case t.Op == "map": // for the keys that are written down
			all := []Value{yes}
			for _, m := range []Value{a, b} {
				for p, ok := m.(VPrim); ok && p.Op == "put"; p, ok = p.Args[0].(VPrim) {
					k := p.Args[1]
					hasA, hasB := prim("has", a, k, t.Args[0]), prim("has", b, k, t.Args[0])
					all = append(all, either(both(hasA, hasB), both(negate(hasA), negate(hasB))),
						either(negate(hasA), c.deepSame(prim("get", a, k, t.Args[0]), prim("get", b, k, t.Args[0]), t.Args[1])))
				}
			}
			return both(all...)
		case t.Op == "[]":
			return prim("==", prim("len", a), prim("len", b))
		}
	}
	return yes
}

func fieldIf(cond, a, b, ty Value) Value {
	return choose(cond, func() Value { return a }, func() Value { return b })
}

// keepsSpec makes sure that a controller doesn't change what it was asked for.
func (c Ctx) keepsSpec(w change, before Value) {
	if w.field >= 0 || w.what != "Update" {
		return
	}
	if w.base != nil {
		c, w.obj = c.merge(before, w.base, w.obj, w.ty)
	}
	is, ty := part(w.obj, w.ty, "Spec")
	if is == nil {
		return
	}
	was, _ := part(before, w.ty, "Spec")
	if a, b := original(is), original(was); !equal(c.level(), a, b) && !c.proves(sameKey(ty, a, b)) {
		fail(w.at, "this may change the Spec of the %s, which says what this controller has to do. If it changes that itself, it can go on for ever", w.ty.D.Name)
	}
}

// ask sends w. then goes on for each answer that there can be: the error, and what is in the object.
func (c Ctx) ask(w change, errType Value, then func(c Ctx, err, left Value) Term) Term {
	if c.careful() {
		return c.askCareful(w, errType, then)
	}
	if c.World.good {
		return c.sendGood(w, errType, then)
	}
	if c.World.phase == alive { // careful runs look at what the others do
		c.sendAny(w)
	}
	// It may have worked or not, and with an error too.
	c.Twice = true
	bad := c.hidden("err", errType)
	err := bad.Env[bad.level()-1]
	bad = bad.assume(prim("same", err, null(errType)), false)
	if w.what == "Delete" || w.what == "DeleteAllOf" {
		then(bad, err, w.obj)
		k := c.World.wakes[w.ty.D.Name]
		c.Comes = c.Comes || w.what == "Delete" && w.field >= 0 && (k.all || k.name && c.proves(c.isKey(w.key)))
		return then(c, null(errType), w.obj)
	}
	bad, left := bad.answer(w, false)
	then(bad, err, left)
	if c.World.phase == deleting && w.field < 0 && (w.what == "Update" || w.what == "Patch" && w.base != nil && c.proves(c.stays(w.base))) && c.proves(negate(c.stays(w.obj))) {
		c.Comes = true // the finalizer is off, so there's nothing left to do
	}
	c, left = c.answer(w, true)
	c.Early = c.Early || w.what == "Create" && c.World.neverReports(w.field)
	return then(c, null(errType), left)
}

// answer is what is in an object after a request, in any run. If it worked, that's what was sent,
// except for what the server fills in.
func (c Ctx) answer(w change, worked bool) (Ctx, Value) {
	field := w.field
	var v Value
	if field < 0 {
		c, v = c.anySite()
	} else {
		c, v = c.found(w.key, w.ty)
		if w.what == "Create" {
			field = -2 // it has a new status, and not the one that it has at last
		}
		v = c.atLast(v, w.ty, w.key, field)
	}
	if !worked {
		return c, v
	}
	if sent := original(w.obj); w.base == nil && w.what == "Status" {
		if x, _ := part(sent, w.ty, "Status"); x != nil {
			v = with(v, w.ty, x, "Status")
		}
	} else if w.base == nil {
		if w.apply {
			c, sent = c.applied(w.obj, w.ty)
		}
		for _, path := range [][]string{{"Status"}, {"ObjectMeta", "ResourceVersion"}, {"ObjectMeta", "UID"}, {"ObjectMeta", "Generation"}, {"ObjectMeta", "DeletionTimestamp"}, {"ObjectMeta", "CreationTimestamp"}} {
			if x, _ := part(v, w.ty, path...); x != nil {
				sent = with(sent, w.ty, x, path...)
			}
		}
		v = c.calledBy(sent, w.key, w.ty)
	}
	return c.saw(v, w.ty, w.key, field), c.copy(v, w.ty)
}

func (c Ctx) saw(v, ty, key Value, field int) Ctx {
	if version, _ := part(v, ty, "ObjectMeta", "ResourceVersion"); version != nil {
		c.Seen = append(c.Seen[:len(c.Seen):len(c.Seen)], seen{version, v, key, field})
	}
	return c
}

// atLast is v with the status that it has at last, if the controller never changes that.
func (c Ctx) atLast(v, ty, key Value, field int) Value {
	if field < 0 || !c.World.neverReports(field) {
		return v
	}
	m, _ := c.table(c.World.fixed, field)
	if s, _ := part(prim("get", m, key, c.World.keyType), ty, "Status"); s != nil {
		return with(v, ty, s, "Status")
	}
	return v
}

func (c Ctx) sendGood(w change, errType Value, then func(c Ctx, err, left Value) Term) (out Term) {
	if c.Kept || c.Outer != nil {
		fail(w.at, "this writes to the cluster at some time while other code runs, and then nobody knows what is there at the end of this Reconcile. Do it in Reconcile itself")
	}
	c.keepsSpec(w, c.Site)
	c, site, all, left, no := c.serve(w, c.Site, c.Now)
	if w.what == "DeleteAllOf" {
		c.Asked = append(c.Asked[:len(c.Asked):len(c.Asked)], used{w.field, c.World.pieces.key, w.at})
	} else if w.field >= 0 {
		c.Asked = append(c.Asked[:len(c.Asked):len(c.Asked)], used{w.field, w.key, w.at})
	}
	out = done
	for _, r := range no {
		if !c.proves(r.unless) {
			bad := c.assume(r.unless, false)
			if !bad.proves(VLit{false}) {
				bad, err := bad.errorIs(r.kind, errType)
				out = then(bad, err, w.obj)
			}
		}
		c = c.assume(r.unless, true)
	}
	if c.proves(VLit{false}) {
		return out
	}
	if w.field >= 0 && (w.what == "Create" || w.what == "Delete") {
		c.Woke = c.Woke || c.noticed(w.field, w.key, c.Now) || c.noticed(w.field, w.key, all)
	}
	if w.field >= 0 && w.key != nil {
		c.Gains = append(slices.Clip(c.Gains), gain{c, all, w.field, w.key})
	}
	c.Site, c.Now, c.Wrote = site, all, true
	return then(c, null(errType), left)
}

// sendAny makes sure that the cluster still matches after w, if it did before. The request can
// come from any run, also one that crashed since then. So nothing is known about what others did,
// and only the version in the object says how old it is.
func (c Ctx) sendAny(w change) {
	c, site := c.anySite()
	c, all := c.anyCluster("(the cluster)")
	names := c.World.all.D.Names
	for field, name := range names {
		if c.World.neverWrites(field) {
			m, _ := c.table(c.World.fixed, field)
			all = with(all, c.World.all, m, name)
		}
	}
	for _, s := range c.Seen { // these are still there, with the same status
		if s.field < 0 || c.World.neverWrites(s.field) || !c.World.neverReports(s.field) {
			continue
		}
		m, elem := c.table(all, s.field)
		if x, _ := part(s.obj, elem, "Status"); x != nil {
			c = c.assume(prim("has", m, s.key, c.World.keyType), true)
			v := with(prim("get", m, s.key, c.World.keyType), elem, x, "Status")
			all = with(all, c.World.all, prim("put", m, s.key, v, c.World.keyType), names[s.field])
		}
	}
	if v, t := part(w.obj, w.ty, "ObjectMeta", "ResourceVersion"); v != nil && w.base == nil && w.what != "Create" && w.what != "Delete" && w.what != "DeleteAllOf" {
		for _, s := range c.Seen {
			if !equal(c.level(), v, s.version) && !c.proves(sameKey(t, v, s.version)) {
				continue
			}
			if w.field < 0 {
				site = s.obj
				break
			}
			m, _ := c.table(all, w.field)
			all = with(all, c.World.all, prim("put", m, w.key, s.obj, c.World.keyType), names[w.field])
			break
		}
	}
	c.keepsSpec(w, site)
	if c.Early {
		return // what counts is what happens later, and then it isn't made any more
	}
	old := c
	c, site2, all2, _, no := c.serve(w, site, all)
	for _, r := range no {
		c = c.assume(r.unless, true)
	}
	verb := verbs[w.what]
	in := c.assume(old.matches(site, all), true)
	if !in.proves(VLit{false}) {
		in.reach(w.at, in.matches(site2, all2), "that the cluster still matches after "+verb+" this "+w.ty.D.Name+", if it did before",
			"this may be a run that read an old state, or one that began before a crash")
	}
	if c.World.flags["closer"] && !c.proves(VLit{false}) {
		c.staysRight(w, old, site, all, site2, all2, "this controller needs several runs, and this may be one that read an old state")
	}
	if c.World.flags["keeps"] && w.field < 0 && w.what == "Update" {
		c.reach(w.at, implies(old.stays(site), c.stays(site2)), "that this leaves the finalizer on", "this may be a run that read an old state")
	}
	if c.World.less != nil && !c.proves(VLit{false}) {
		c.reach(w.at, prim("<=", c.howFar(site2, all2), old.howFar(site, all)), "that "+verb+" this "+w.ty.D.Name+" never makes "+c.World.less.Decl.Name+" larger",
			"this may be a run that read an old state, or one that began before a crash")
	}
}

// reach is mustProve, with an error that only shows the part that can't be proved.
func (c Ctx) reach(at token.Pos, goal Value, what, note string) {
	// Take a && b apart. Every round looks at a smaller part.
	is := func(v Value, b bool) bool { l, ok := v.(VLit); return ok && l.V == b }
	for {
		v, ok := goal.(VIf)
		if ok && c.World.pieces.used+len(c.Where) > 0 { // what is known about one item is easier to read
			if is(v.Else, true) {
				c, goal = c.assumeParts(v.Cond, true), v.Then
				continue
			} else if is(v.Then, true) {
				c, goal = c.assumeParts(v.Cond, false), v.Else
				continue
			}
		}
		if !ok || is(v.Else, false) == is(v.Then, false) || is(v.Else, true) {
			break
		}
		if is(v.Else, false) { // v.Cond && v.Then
			if goal = v.Cond; c.proves(goal) {
				c, goal = c.assume(v.Cond, true), v.Then
			}
			continue
		}
		if goal = negate(v.Cond); !c.proves(goal) { // !v.Cond && v.Else
			if or, ok := v.Cond.(VIf); ok && is(or.Then, true) {
				goal = VIf{or.Cond, VLit{false}, negate(or.Else)}
				if is(negate(or.Else), true) {
					break
				}
				continue
			}
			break
		}
		c, goal = c.assume(v.Cond, false), v.Else
	}
	if c.proves(goal) {
		return
	}
	goal = c.shorter(goal)
	if note != "" {
		note = "\n    " + note
	}
	c.Facts = c.Facts[:len(c.Facts):len(c.Facts)]
	err := try(func() { c.mustProve(at, what, goal) })
	kind := strings.ToLower(shortName(c.World.site.D.Name))
	text := strings.NewReplacer(c.show(c.wholeKey(c.World.key)), "req", c.show(c.World.key), "req", "(the cluster)", "cluster", "("+kind+")", kind).Replace(err.Msg)
	if strings.Contains(text, someKey) || strings.Contains(text, someIndex[0]) {
		text = c.aboutOne(text)
	}
	var lines []string
	for _, l := range strings.Split(text, "\n") {
		if (strings.HasSuffix(l, ` != ""`) || strings.Contains(l, "!(!(")) && !strings.Contains(l, "need  ") { // everything on the server has a name and a version
			if head, _, ok := strings.Cut(l, "know  "); ok {
				lines = append(lines, head+"know  ")
			}
			continue
		}
		if n := len(lines); n > 0 && strings.HasSuffix(lines[n-1], "know  ") {
			lines[n-1] += strings.TrimSpace(l)
			continue
		}
		lines = append(lines, l)
	}
	fail(at, "%s%s", strings.Join(lines, "\n"), note)
}

var notNil = regexp.MustCompile(`^\w+ != nil$`)

// assumeParts is assume, with a && b as two facts.
func (c Ctx) assumeParts(v Value, is bool) Ctx {
	if x, ok := v.(VIf); ok {
		switch {
		case isLit(x.Then, false) && isLit(x.Else, true):
			return c.assumeParts(x.Cond, !is)
		case is && isLit(x.Else, false):
			return c.assumeParts(x.Cond, true).assumeParts(x.Then, true)
		case !is && isLit(x.Then, true):
			return c.assumeParts(x.Cond, false).assumeParts(x.Else, false)
		}
	}
	return c.assume(v, is)
}

// aboutOne makes an error shorter if it's about an item that stands for any other. Most of what is
// known then is what the checker found out about the loops, which is only of use to itself.
func (c Ctx) aboutOne(text string) string {
	text = strings.NewReplacer("types.NamespacedName{Namespace: some key.Namespace, Name: some key.Name}", someKey, "(the cluster in the loop)", "cluster").Replace(text)
	// The object that this is about is a struct in which each field may have changed.
	site := c.World.site.D.Name + "{"
	for from := strings.Index(text, site); from >= 0; from = strings.Index(text, site) {
		depth, to := 0, from
		for ; to < len(text); to++ {
			if text[to] == '{' {
				depth++
			} else if text[to] == '}' {
				if depth--; depth == 0 {
					break
				}
			}
		}
		text = text[:from] + strings.ToLower(shortName(c.World.site.D.Name)) + text[min(to+1, len(text)):]
	}
	const start = "    know  "
	head, known, ok := strings.Cut(text, start)
	if !ok {
		return text
	}
	var keep []string
	for _, l := range strings.Split(known, "\n") {
		l = strings.TrimSpace(l)
		if s, ok := strings.CutPrefix(l, "!(!("); ok {
			l = strings.TrimSuffix(s, "))")
		}
		inside := func(s string) bool { return strings.Contains(l, s) }
		if !slices.ContainsFunc([]string{"every(", "·", whereIn, "(somebody else's", "(if ", " about other things", "result of "}, inside) && len(l) < 300 && !notNil.MatchString(l) {
			keep = append(keep, l)
		}
	}
	keep = keep[max(0, len(keep)-6):] // the last ones are about this item
	if len(keep) == 0 {
		keep = []string{"nothing else about that"}
	}
	text = head + strings.Join(keep, "\n")
	var names []string
	for _, i := range someIndex {
		if strings.Contains(strings.ReplaceAll(text, someKey, ""), i) {
			names = append(names, i+" is any place in the list")
		}
	}
	if strings.Contains(text, someKey) {
		names = append(names, someKey+" is the name of any object")
	}
	return head + start + strings.Join(keep, "\n          ") + "\n    here  " + strings.Join(names, ", ")
}

// shorter leaves out the cases of v that can't be.
func (c Ctx) shorter(v Value) Value {
	switch x := v.(type) {
	case VIf:
		if c.proves(x.Cond) {
			return c.shorter(x.Then)
		} else if c.proves(negate(x.Cond)) {
			return c.shorter(x.Else)
		}
		x.Cond, x.Then, x.Else = c.shorter(x.Cond), c.assume(x.Cond, true).shorter(x.Then), c.assume(x.Cond, false).shorter(x.Else)
		return x
	case VPrim:
		x.Args = slices.Clone(x.Args)
		for i, a := range x.Args {
			x.Args[i] = c.shorter(a)
		}
		return prim(x.Op, x.Args...)
	}
	return v
}

// errorIs is an error of which apierrors.IsNotFound and the like know what it is.
func (c Ctx) errorIs(kind string, errType Value) (Ctx, Value) {
	c = c.hidden("err", errType)
	err := c.Env[c.level()-1]
	c = c.assume(prim("same", err, null(errType)), false)
	for _, k := range []string{"IsNotFound", "IsAlreadyExists", "IsConflict", "IsInvalid", "IsForbidden", "IsTimeout"} {
		c = c.assume(c.errorOf(k, err), k == kind)
	}
	return c, err
}

func (c Ctx) mayFail(at token.Pos, err Value, ok ...string) Ctx {
	if !c.World.good {
		c.Failures = append(c.Failures[:len(c.Failures):len(c.Failures)], failure{err, at, ok})
	}
	return c
}

// wakesFor gives the answers to w that don't need another try. They say that the server has something
// else than what this run has read. If the controller sees all changes, then it's called again for
// that. But Owns only looks at objects that have the owner, before or after the change.
func (c Ctx) wakesFor(w change) []string {
	k := c.World.wakes[w.ty.D.Name]
	some := w.field < 0 || k.all || k.name && w.key != nil && c.proves(c.isKey(w.key))
	switch w.what {
	case "Create":
		for _, u := range c.Asked {
			if !some && (u.field < 0 || u.field == w.field) && (u.field < 0 || !c.proves(negate(sameKey(c.World.keyType, u.key, w.key)))) {
				return nil
			}
		}
		return []string{"IsAlreadyExists"}
	case "Delete", "DeleteAllOf":
		return staleErrors // it isn't there, and that isn't old
	}
	if v, t := part(w.obj, w.ty, "ObjectMeta", "ResourceVersion"); v != nil && !some && k.owner {
		for _, s := range c.Seen {
			some = some || (equal(c.level(), v, s.version) || c.proves(sameKey(t, v, s.version))) && c.proves(c.isControlled(s.obj, w.ty))
		}
	}
	if some {
		return staleErrors
	}
	return nil
}

// anyWakes is for a func that may have asked for anything.
func (c Ctx) anyWakes() []string {
	if c.World.missesSome() {
		return nil
	}
	return staleErrors
}

var staleErrors = []string{"IsNotFound", "IsAlreadyExists", "IsConflict"}

// errorOf is apierrors.IsNotFound(err) and the like.
func (ck *Checker) errorOf(kind string, err Value) Value {
	for name, path := range ck.Paths {
		if g := ck.Globals[name+"."+kind]; g != nil && path == errorsPath {
			return apply(g.Val, err)
		}
	}
	return VLit{false}
}

// lost finds a request that failed for good, as far as this run is concerned. If that was because
// the run read something old, then it's called again as soon as the new state arrives.
func (c Ctx) lost(from int, unless Value, hint string) {
	if c.World == nil || c.Retries || c.Comes {
		return
	}
	for _, f := range c.Failures[from:] {
		goal := either(prim("same", f.err, null(VPrim{Op: "error"})), unless)
		for _, k := range f.ok {
			goal = either(goal, c.errorOf(k, f.err))
		}
		if !c.proves(goal) {
			more := ""
			for _, k := range staleErrors {
				if !slices.Contains(f.ok, k) && c.proves(either(goal, c.errorOf(k, f.err))) {
					more = ". It goes on here if apierrors." + k + " holds, but Owns only wakes this controller for objects that have the owner, and EnqueueRequestForObject only the one with the same name. This may be another one"
				}
			}
			fail(f.at, "if this fails, nothing may call Reconcile again. Return the error, or a RequeueAfter%s%s", more, hint)
		}
	}
}

// arrived is for the end of a run.
func (c Ctx) arrived(at token.Pos, out []Value) {
	w := c.World
	if w == nil || c.Kept || w.phase == careful || c.proves(VLit{false}) {
		return
	}
	if !w.good {
		c.lost(0, c.again(out), "")
		return
	}
	if w.phase == deleting {
		c.gone(at, out)
		return
	}
	goal := c.matches(c.Site, c.Now)
	last := c.assume(c.again(out), false) // or there's another run anyway
	if w.less == nil && !c.proves(goal) && (c.Wrote || c.proves(c.again(out))) && c.oneMore(out) {
		w.flags["closer"] = true
		last.wakesLater(at, true)
		return
	}
	note := "a run in which nothing fails can end here, and it can start from any state of the cluster"
	if w.less == nil {
		note += ". If it takes several runs, add  decreases f  to say how far there is to go"
	}
	if w.less != nil && !c.proves(goal) {
		now := c.howFar(c.Site, c.Now)
		var closer Value = both(prim("<=", VLit{int64(0)}, now), prim("<", now, w.before))
		if !c.Wrote && !c.proves(c.again(out)) {
			fail(at, "can't prove that %s holds here, and nothing calls Reconcile again: this run may have written nothing, and it returns no RequeueAfter", w.match.Decl.Name)
		}
		c.reach(at, either(goal, closer), "that the cluster matches at the end, or that "+w.less.Decl.Name+" is smaller than before", note)
	} else {
		c.reach(at, goal, "that "+w.match.Decl.Name+" holds at the end", note)
	}
	last.wakesLater(at, c.proves(goal))
}

// wakesLater checks that if somebody breaks the match later, something calls Reconcile again. Owns
// only does that for objects that have the owner. If a run may end without a match, that has to
// hold for everything it looked at.
func (c Ctx) wakesLater(at token.Pos, matches bool) {
	w := c.World
	check := func(at token.Pos, field int, key, goal Value) {
		m, elem := c.table(c.Now, field)
		ty := elem.(VData)
		if c.proves(goal) {
			return
		}
		if k := w.wakes[ty.D.Name]; !k.owner {
			fail(at, "nothing may wake this controller when somebody changes this %s. EnqueueRequestForObject calls Reconcile with the name and namespace of the %s itself, and that isn't known to be the name of a %s here. Use handler.EnqueueRequestsFromMapFunc",
				ty.D.Name, ty.D.Name, w.site.D.Name)
		}
		has := prim("has", m, key, w.keyType)
		if !c.proves(has) && c.proves(either(negate(has), c.isControlled(prim("get", m, key, w.keyType), ty))) {
			fail(at, "nothing may wake this controller when somebody else makes this %s, because there may be none at the end of a run. Owns(&%s{}) only looks at those that have the %s as their controller. Use Watches",
				ty.D.Name, ty.D.Name, w.site.D.Name)
		}
		fail(at, "nothing may wake this controller when somebody changes this %s. Owns(&%s{}) only looks at those that have the %s as their controller, and that isn't known here at the end of a run. Use ctrl.SetControllerReference in every run, or Watches",
			ty.D.Name, ty.D.Name, w.site.D.Name)
	}
	if !matches && !c.proves(VLit{false}) {
		for _, u := range c.Asked {
			if u.field < 0 {
				if w.missesSome() {
					fail(at, "this run may end without a match after a loop that writes to the cluster, and the checker can't tell whether something calls Reconcile again: Owns only looks at objects that have the %s as their controller. Use Watches with handler.EnqueueRequestsFromMapFunc", w.site.D.Name)
				}
				continue
			}
			m, elem := c.table(c.Now, u.field)
			if !w.wakes[elem.(VData).D.Name].all {
				check(u.at, u.field, u.key, c.noticedAt(m, u.key, elem.(VData)))
			}
		}
	}
	p := w.pieces
	for n, t := range p.owners {
		field, where := p.field[p.whose[n]], at
		for _, u := range c.Asked {
			if u.field == field {
				where = u.at
			}
		}
		check(where, field, c.piece(p.keys[p.whose[n]], c.Site, c.Now), c.piece(t, c.Site, c.Now))
	}
}

// again says that the results ask for another run.
func (c Ctx) again(out []Value) Value {
	if len(out) != 2 {
		return VLit{false}
	}
	want := negate(prim("same", out[1], null(VPrim{Op: "error"})))
	if c.Terminal {
		want = VLit{false}
	}
	for _, l := range c.World.decl.Results[:1] {
		t, _ := (Ctx{Checker: c.Checker}).typ(l.Type)
		ty := eval(nil, t)
		if v, _ := part(out[0], ty, "RequeueAfter"); v != nil {
			want = either(want, prim("<", VLit{int64(0)}, v))
		}
		if v, _ := part(out[0], ty, "Requeue"); v != nil {
			want = either(want, v)
		}
	}
	return want
}

// ---- Calls

// origin gives the path of the package that a func is from, and its name there.
func (ck *Checker) origin(name string) (path, own string) {
	pkg, own, ok := strings.Cut(name, ".")
	if !ok {
		return "", name
	}
	return ck.Paths[pkg], own
}

// inCluster runs a call that has to do with the cluster, or gives false.
func (c Ctx) inCluster(e *Call, g *Global, id *Ident, args []argument, want []Value, then func(Ctx, []Value) Term) (Term, bool) {
	if c.World == nil {
		return nil, false
	}
	if g.Decl.Body != nil {
		return c.inline(e, g, id, want, then)
	}
	path, own := c.origin(g.Decl.Name)
	name := own[strings.LastIndex(own, ".")+1:]
	if path == clientPath && (c.Kept || c.Outer != nil) && strings.Contains(own, ".") && name != "Status" && name != "Scheme" {
		fail(id.At, "with settles, only Reconcile itself and the funcs that it calls can use the client for now, and not a goroutine or a func that is kept")
	}
	run := func(next func(c Ctx, before Ctx, vals []Value) Term) (Term, bool) {
		return c.runArgs(e, g, id, args, func(c Ctx, args []argument) Term {
			return c.effectsOf(e, g, id, args, want, func(c2 Ctx, vals []Value) Term {
				before := c
				before.Held = c2.ArgHeld
				return next(c2, before, slices.Clone(vals))
			})
		}), true
	}
	errAt := func(vals []Value) *Value { return &vals[len(vals)-1] }
	errType := Value(VPrim{Op: "error"})
	switch {
	case path == clientPath && strings.Contains(own, "."):
		switch name {
		case "Get":
			return run(func(c, before Ctx, vals []Value) Term {
				c.Live = c.asksServer(e)
				return c.get(before, id.At, c.wholeKey(c.Args[2]), c.Args[3], func(c Ctx, err Value) Term {
					*errAt(vals) = err
					return then(c, slices.Clone(vals))
				})
			})
		case "Create", "Update", "Delete", "Patch", "DeleteAllOf", "Apply":
			what := name
			if strings.HasPrefix(own, "SubResource") {
				what = "Status " + name
			}
			return run(func(c, before Ctx, vals []Value) Term {
				w, ptr := c.request(before, id.At, what, c.Args[2])
				if w == nil {
					if c.World.good && !c.careful() {
						c = c.assume(prim("same", *errAt(vals), null(errType)), true)
						*errAt(vals) = null(errType)
					}
					return then(c.mayFail(id.At, *errAt(vals), staleErrors...), vals)
				}
				ok := c.wakesFor(*w)
				return c.ask(*w, errType, func(c Ctx, err, left Value) Term {
					vals := slices.Clone(vals)
					*errAt(vals) = err
					return then(c.putAt(ptr, left).mayFail(id.At, err, ok...), vals)
				})
			})
		case "List":
			return run(func(c, before Ctx, vals []Value) Term {
				if c.World.good && !c.careful() {
					*errAt(vals) = null(errType)
				}
				c.Live = c.asksServer(e)
				if c.careful() { // it may also fail
					c.Twice = true
					bad := c.assume(prim("same", *errAt(vals), null(errType)), false)
					then(bad, vals)
					vals = slices.Clone(vals)
					*errAt(vals) = null(errType)
				}
				if elem := before.elemOf(c.Args[2]); elem != nil {
					c.World.reads[strings.TrimSuffix(elem.D.Name, "List")] = id.At
				}
				c = c.listed(id.At, before)
				c.Live = false
				return then(c.mayFail(id.At, *errAt(vals), staleErrors...), vals)
			})
		}
	case path == clientPath && own == "ObjectKeyFromObject":
		return run(func(c, before Ctx, vals []Value) Term {
			if v, _, ty := before.object(c.Args[0]); ty != nil {
				vals[0] = c.keyOf(v, *ty)
			}
			return then(c, vals)
		})
	case path == utilPath && (own == "CreateOrUpdate" || own == "CreateOrPatch"):
		return c.createOrUpdate(e, args, own == "CreateOrPatch", then), true
	case (path == utilPath || path == ctrlPath) && own == "SetControllerReference":
		return run(func(c, before Ctx, vals []Value) Term {
			owner, _, ownerType := before.object(c.Args[0])
			v, ptr, ty := before.object(c.Args[1])
			if c.World.good && !c.careful() {
				vals[0] = null(errType)
			}
			if ty == nil || ownerType == nil {
				return then(c, vals)
			}
			c, v = c.unknownPart(v, *ty, "(owner references)", "ObjectMeta", "OwnerReferences")
			refs, _ := part(v, *ty, "ObjectMeta", "OwnerReferences")
			uid, _ := part(owner, *ownerType, "ObjectMeta", "UID")
			if refs != nil && uid != nil {
				c = c.assume(either(negate(prim("same", vals[0], null(errType))), controlled(refs, uid)), true)
			}
			return then(c.putAt(ptr, v), vals)
		})
	case path == utilPath && (own == "AddFinalizer" || own == "RemoveFinalizer" || own == "ContainsFinalizer"):
		return run(func(c, before Ctx, vals []Value) Term {
			v, ptr, ty := before.object(c.Args[0])
			if ty == nil {
				return then(c, vals)
			}
			list, _ := part(v, *ty, "ObjectMeta", "Finalizers")
			has := finalizerIn(list, c.Args[1])
			switch own {
			case "ContainsFinalizer":
				vals[0] = has
				return then(c, vals)
			case "AddFinalizer":
				vals[0], list = negate(has), prim(withFin, list, c.Args[1])
			default:
				vals[0], list = has, prim(withoutFin, list, c.Args[1])
			}
			return then(c.putAt(ptr, with(v, *ty, list, "ObjectMeta", "Finalizers")), vals)
		})
	case path == metaPath && own == "Time.IsZero":
		return run(func(c, before Ctx, vals []Value) Term {
			x := c.method(e).Args[0]
			if f, ok := x.(*Sel); ok && f.Name == "DeletionTimestamp" {
				_, ty := before.infer(x)
				vals[0] = prim("same", c.Args[0], null(ty)) // the server never sends a zero
			}
			return then(c, vals)
		})
	case path == utilPath && own == "SetOwnerReference":
		field := "OwnerReferences"
		return run(func(c, before Ctx, vals []Value) Term {
			v, ptr, ty := before.object(c.Args[1])
			if ty == nil {
				return then(c, vals)
			}
			c, v = c.unknownPart(v, *ty, "("+strings.ToLower(field)+")", "ObjectMeta", field)
			return then(c.putAt(ptr, v), vals)
		})
	case path == metaPath && own == "IsControlledBy":
		return run(func(c, before Ctx, vals []Value) Term {
			v, _, ty := before.object(c.Args[0])
			owner, _, ownerType := before.object(c.Args[1])
			if ty != nil && ownerType != nil {
				refs, _ := part(v, *ty, "ObjectMeta", "OwnerReferences")
				if uid, _ := part(owner, *ownerType, "ObjectMeta", "UID"); refs != nil && uid != nil {
					vals[0] = controlled(refs, uid)
				}
			}
			return then(c, vals)
		})
	case path == "fmt" && own == "Sprintf":
		return run(func(c, before Ctx, vals []Value) Term {
			if text := before.formatted(c.Args[0], args[1:]); text != nil {
				vals[0] = text
			}
			return then(c, vals)
		})
	case path == clientPath && own == "MergeFrom":
		return run(func(c, before Ctx, vals []Value) Term {
			if v, _, ty := before.object(c.Args[0]); ty != nil {
				c.Patches = append(c.Patches[:len(c.Patches):len(c.Patches)], patch{vals[0], v})
			}
			return then(c, vals)
		})
	case path == conversionPath && strings.HasSuffix(own, ".DeepEqual") && len(args) == 3:
		return run(func(c, before Ctx, vals []Value) Term {
			var ty Value
			try(func() { _, ty = before.infer(args[1].Expr) })
			a, ok1 := unboxed(c.Args[1])
			b, ok2 := unboxed(c.Args[2])
			if ok1 && ok2 && ty != nil && equal(c.level(), c.Args[1].(VPrim).Args[0], c.Args[2].(VPrim).Args[0]) {
				c = c.assume(either(negate(vals[0]), c.deepSame(original(a), original(b), ty)), true)
			}
			return then(c, vals)
		})
	case strings.HasSuffix(own, ".DeepCopy") && len(args) == 1:
		return run(func(c, before Ctx, vals []Value) Term {
			if v, _, ty := before.object(c.Args[0]); ty != nil {
				c = c.putAt(vals[0], c.copy(v, *ty))
			}
			return then(c, vals)
		})
	case path == reconcilePath && own == "TerminalError":
		if c.Kept || c.Retries {
			fail(id.At, "with settles, TerminalError has to be in Reconcile itself for now, or in a func that it calls")
		}
		return run(func(c, before Ctx, vals []Value) Term {
			c.Terminal = true
			return then(c, vals)
		})
	case path == retryPath && own == "RetryOnConflict":
		if lit := c.litOf(args[1].Expr); lit != nil {
			scope := c
			k := c.closure(lit, &scope)
			if !c.World.good {
				// What a round changes is anything when the next one starts. So go on until there is
				// nothing new, and then all rounds are like that one.
				changes, same := map[int]bool{}, true
				in := c
				for more := true; more && same; {
					more = false
					in = c.anyIn(changes)
					in.Retries = true
					in.runs(k, id.At, nil, func(c2 Ctx, _ []Value) Term {
						now, ok := in.differs(c2)
						same = same && ok
						for _, i := range now {
							more = more || !changes[i]
							changes[i] = true
						}
						return done
					})
				}
				if same {
					// After the last try, either it worked or not.
					bad := in
					bad.Retries = c.Retries
					bad = bad.hidden("err", errType)
					err := bad.Env[bad.level()-1]
					bad = bad.assume(prim("same", err, null(errType)), false)
					bad.Last = k.results
					then(bad.mayFail(id.At, err, bad.anyWakes()...), []Value{err})
					return in.runs(k, id.At, nil, func(c2 Ctx, vals []Value) Term {
						worked := prim("same", vals[0], null(errType))
						if c2.proves(negate(worked)) {
							return done
						}
						c2 = c2.assume(worked, true)
						c2.Retries, c2.Last = c.Retries, k.results
						return then(c2, []Value{null(errType)})
					}), true
				}
			} else { // nobody interferes, so there is one round
				return c.runs(k, id.At, nil, func(c Ctx, vals []Value) Term {
					c.Last = k.results
					return then(c, vals)
				}), true
			}
		}
		was, failures := c.Retries, c.Failures
		c.Retries = true
		return run(func(c, before Ctx, vals []Value) Term {
			c.Retries, c.Failures = was, failures
			return then(c.mayFail(id.At, vals[0], c.anyWakes()...), vals)
		})
	}
	return nil, false
}

// differs gives the parts of the memory that differ in c2. ok is false if more than that does.
func (c Ctx) differs(c2 Ctx) (changed []int, ok bool) {
	for i, l := range c.Locals {
		if k := c2.current(l.ID); k != c.current(l.ID) && i == c.current(l.ID) && !equal(c2.level(), c2.Env[k], c.Env[i]) {
			return nil, false
		}
	}
	for at, m := range c.Held {
		i := c2.find(m.Ptr)
		if i < 0 || c2.Held[i].Read != m.Read || c2.Held[i].Frozen != m.Frozen {
			return nil, false
		}
		if !equal(c2.level(), c2.Held[i].Val, m.Val) {
			if m.Read {
				return nil, false
			}
			changed = append(changed, at)
		}
	}
	return changed, len(c.Started) == len(c2.Started)
}

// anyIn forgets what is in these parts of the memory.
func (c Ctx) anyIn(parts map[int]bool) Ctx {
	c.Held = slices.Clone(c.Held)
	for i := range c.Held {
		if parts[i] {
			c = c.hidden("("+c.show(c.Held[i].Ptr)+" after a try)", c.Held[i].Type)
			c.Held[i].Val = c.Env[c.level()-1]
		}
	}
	return c
}

// object finds what is in an argument such as &site. ty is nil if that isn't known.
func (c Ctx) object(arg Value) (v, ptr Value, ty *VData) {
	if b, ok := arg.(VPrim); ok && b.Op == "boxed" {
		arg = b.Args[1]
	}
	if i := c.find(arg); i >= 0 {
		if d, ok := c.Held[i].Type.(VData); ok && d.D.Struct {
			return c.Held[i].Val, arg, &d
		}
	}
	return nil, nil, nil
}

func (c Ctx) elemOf(arg Value) *VData {
	_, _, ty := c.object(arg)
	return ty
}

// putAt puts v in the memory at ptr.
func (c Ctx) putAt(ptr, v Value) Ctx {
	if i := c.find(ptr); i >= 0 && !c.Held[i].Read {
		c.Held = append([]cell(nil), c.Held...)
		c.Held[i].Val = v
	}
	return c
}

// kindOf says where the cluster has the objects of this type: -1 for the one that the controller is
// for, and -2 for nowhere.
func (c Ctx) kindOf(ty VData) int {
	w := c.World
	if ty.D == w.site.D {
		return -1
	}
	for i := range w.all.D.Names {
		if eval(w.all.Args, w.all.D.Cons[0].Fields[i]).(VPrim).Args[1].(VData).D == ty.D {
			return i
		}
	}
	return -2
}

// request is what a call asks the server to do, or nil if that can't matter.
func (c Ctx) request(before Ctx, at token.Pos, what string, arg Value) (*change, Value) {
	v, ptr, ty := before.object(arg)
	if ty == nil {
		fail(at, "it isn't known here what kind of object this is, so nobody can say whether the cluster still matches")
	}
	field := c.kindOf(*ty)
	if field == -2 {
		return nil, nil
	}
	w := &change{what: what, field: field, obj: v, ty: *ty, at: at}
	w.key = c.keyOf(v, *ty)
	if what == "Create" {
		if n, t := part(v, *ty, "ObjectMeta", "Name"); n != nil && !hasLetters(n) && !c.proves(negate(sameKey(t, n, VLit{""}))) {
			fail(at, "this %s gets a name from the server, or none is known here. Then a run that reads an old state can make one too many. Give it a name that is the same in every run", ty.D.Name)
		}
	}
	if n, _ := part(v, *ty, "ObjectMeta", "Name"); field >= 0 && n != nil {
		if fixed, ok := n.(VLit); ok && fixed.V != any("") {
			fail(at, "this %s has the same name for every %s. If there are two, then each one changes what the other one made. Use a name that has req.Name in it", ty.D.Name, c.World.site.D.Name)
		}
	}
	if field >= 0 {
		c.onlyMine(at, w.key, "the key of this "+ty.D.Name)
	}
	if field == -1 {
		mine := c.isKey(w.key)
		if what == "Create" || c.proves(negate(mine)) {
			return nil, nil // it's another one
		}
		if !c.proves(mine) && c.World.phase == deleting && !c.World.good {
			return nil, nil // this is only about what fails, and the careful runs have looked at the rest
		}
		if !c.proves(mine) {
			fail(at, "can't prove that this is the %s that the request is for, or that it isn't", ty.D.Name)
		}
		if what == "Delete" || what == "DeleteAllOf" {
			fail(at, "this deletes the %s that says what this controller has to do", ty.D.Name)
		}
	}
	if c.World.did[field] == nil {
		c.World.did[field] = map[string]bool{}
	}
	c.World.did[field][what] = true
	switch what {
	case "Create", "Update", "Delete":
	case "DeleteAllOf":
		if asked, all := c.askedFor(at, before, *ty); all {
			w.asked = asked
		}
	case "Status Update":
		w.what = "Status"
	case "Patch", "Status Patch":
		if c.isClientVar(c.Args[3], "Apply") {
			c.canApply(w, what)
			w.what, w.apply = "Update", true
			c.World.did[field]["Create"] = true
			break
		}
		for _, p := range c.Patches {
			if equal(c.level(), p.val, c.Args[3]) {
				w.base = p.base
			}
		}
		if w.base == nil {
			fail(at, "with settles, a patch has to be client.Apply, or come from client.MergeFrom in the same run for now")
		}
		w.what = map[string]string{"Patch": "Update", "Status Patch": "Status"}[what]
	default:
		fail(at, "%s of a %s isn't supported with settles for now. Use Create, Update, CreateOrUpdate, or Patch with client.Apply or client.MergeFrom", what, ty.D.Name)
	}
	return w, ptr
}

// onlyMine makes sure that what is made from the name of the site is about its namespace as well.
// "default/web" and "other/web" are two objects, and each one has a run of its own.
func (c Ctx) onlyMine(at token.Pos, v Value, what string) {
	if c.World.alone {
		return
	}
	k := c.wholeKey(c.World.key).(VCon)
	d := c.World.keyType.D
	if !occursInside(c.level(), k.Args[d.field("Name")], v) || occursInside(c.level(), k.Args[d.field("Namespace")], v) {
		return
	}
	kind := shortName(c.World.site.D.Name)
	fail(at, "%s has the name of the %s in it, but not its namespace. Two of them can have the same name in different namespaces, and then each one changes what the other one made. Put req.Namespace in it as well, as in  req.Namespace + \"-\" + req.Name . If a %s has no namespace, then its type needs the comment  // +kubebuilder:resource:scope=Cluster",
		what, kind, kind)
}

// formatted is fmt.Sprintf(format, args...) for %s with strings and %d with ints, because that's how
// many controllers make names. It's nil for the rest.
func (c Ctx) formatted(format Value, args []argument) Value {
	f, ok := format.(VLit)
	text, ok2 := f.V.(string)
	if !ok || !ok2 {
		return nil
	}
	var out Value
	add := func(v Value) {
		if v == any(VLit{""}) {
			return
		}
		if out == nil {
			out = v
			return
		}
		out = prim(opaque+"join", out, v)
	}
	for text != "" {
		plain, rest, verb := strings.Cut(text, "%")
		if plain != "" {
			add(VLit{plain})
		}
		if !verb {
			break
		}
		if rest == "" || len(args) == 0 {
			return nil
		}
		var v, ty Value
		if err := try(func() {
			var t Term
			t, ty = c.infer(args[0].Expr)
			v = eval(c.Env, t)
		}); err != nil {
			return nil
		}
		switch t, _ := ty.(VPrim); {
		case rest[0] == 's' && t.Op == "string":
			add(v)
		case rest[0] == 'd' && isNum(ty):
			add(prim(opaque+"decimal", v))
		default:
			return nil
		}
		text, args = rest[1:], args[1:]
	}
	if len(args) > 0 {
		return nil
	}
	return out
}

// hasLetters finds a text that can't be empty.
func hasLetters(v Value) bool {
	switch x := v.(type) {
	case VLit:
		return x.V != any("")
	case VPrim:
		return x.Op == opaque+"decimal" || (x.Op == "+" || x.Op == opaque+"join") && (hasLetters(x.Args[0]) || hasLetters(x.Args[1]))
	}
	return false
}

// get reads one object.
func (c Ctx) get(before Ctx, at token.Pos, key, arg Value, then func(c Ctx, err Value) Term) (out Term) {
	errType := Value(VPrim{Op: "error"})
	_, ptr, ty := before.object(arg)
	field := -2
	if ty != nil {
		field = c.kindOf(*ty)
		if _, known := c.World.reads[ty.D.Name]; !known {
			c.World.reads[ty.D.Name] = at
		}
	}
	w := c.World
	mine := field == -1 && c.proves(c.isKey(key))
	fails := func(c Ctx, kind string) Term {
		c, err := c.errorIs(kind, errType)
		return then(c, err)
	}
	if field >= 0 {
		c.Asked = append(c.Asked[:len(c.Asked):len(c.Asked)], used{field, key, at})
	}
	if !w.good {
		c.Twice = true
		bad := c.hidden("err", errType)
		err := bad.Env[bad.level()-1]
		bad = bad.assume(prim("same", err, null(errType)), false)
		if field >= 0 && w.neverWrites(field) {
			m, _ := bad.table(w.fixed, field)
			bad = bad.assume(either(negate(bad.errorOf("IsNotFound", err)), negate(prim("has", m, key, w.keyType))), true)
		}
		out = then(bad.mayFail(at, err, staleErrors...), err)
		if ty == nil {
			return then(c, null(errType))
		}
		var v Value
		switch {
		case mine:
			c, v = c.anySite()
		case field >= 0 && w.neverWrites(field):
			m, _ := c.table(w.fixed, field)
			c = c.assume(prim("has", m, key, w.keyType), true)
			v = c.calledBy(prim("get", m, key, w.keyType), key, *ty)
			c = c.hasVersion(v, *ty)
		default:
			c, v = c.found(key, *ty)
			v = c.atLast(v, *ty, key, field)
		}
		if field > -2 {
			c = c.saw(v, *ty, key, field)
		}
		return then(c.putAt(ptr, c.copy(v, *ty)), null(errType))
	}
	live := c.Live
	c.Live = false
	if w.phase == careful && live && (mine || field >= 0) { // this is what there is, or it fails
		c.Twice = true
		bad := c.hidden("err", errType)
		err := bad.Env[bad.level()-1]
		bad = bad.assume(prim("same", err, null(errType)), false)
		if field >= 0 {
			m, _ := bad.table(bad.Now, field)
			bad = bad.assume(either(negate(bad.errorOf("IsNotFound", err)), negate(prim("has", m, key, w.keyType))), true)
			m, _ = c.table(c.Now, field)
			c = c.assume(prim("has", m, key, w.keyType), true)
		}
		then(bad, err)
		if c.proves(VLit{false}) {
			return done
		}
		v := c.Site
		if field >= 0 {
			m, _ := c.table(c.Now, field)
			v = c.calledBy(prim("get", m, key, w.keyType), key, *ty)
			c = c.hasVersion(v, *ty)
		}
		c = c.saw(v, *ty, key, field)
		return then(c.putAt(ptr, c.copy(v, *ty)), null(errType))
	}
	if w.phase == careful && !(field >= 0 && w.neverWrites(field)) {
		c.Twice = true
		bad := c.hidden("err", errType)
		err := bad.Env[bad.level()-1]
		then(bad.assume(prim("same", err, null(errType)), false), err)
		if ty == nil {
			return then(c, null(errType))
		}
		var v Value
		if mine {
			c, v = c.anySite()
			c = c.read(v)
		} else {
			c, v = c.found(key, *ty)
		}
		if field > -2 {
			c = c.saw(v, *ty, key, field)
		}
		return then(c.putAt(ptr, c.copy(v, *ty)), null(errType))
	}
	if mine {
		return then(c.putAt(ptr, c.copy(c.Site, w.site)), null(errType))
	}
	c.Twice = true
	if field < 0 {
		out = fails(c, "IsNotFound")
		if ty != nil {
			var v Value
			c, v = c.found(key, *ty)
			c = c.putAt(ptr, c.copy(v, *ty))
		}
		return then(c, null(errType))
	}
	m, _ := c.table(c.Now, field)
	has := prim("has", m, key, w.keyType)
	out = done
	if !c.proves(has) {
		out = fails(c.assume(has, false), "IsNotFound")
	}
	if !c.proves(negate(has)) {
		c = c.assume(has, true)
		v := c.calledBy(prim("get", m, key, w.keyType), key, *ty)
		c = c.hasVersion(v, *ty).stillThere(v, *ty)
		out = then(c.putAt(ptr, c.copy(v, *ty)), null(errType))
	}
	return out
}

// found is some object with this key.
func (c Ctx) found(key Value, ty VData) (Ctx, Value) {
	c = c.hidden("(some "+strings.ToLower(shortName(ty.D.Name))+")", ty)
	v := c.calledBy(c.Env[c.level()-1], key, ty)
	return c.hasVersion(v, ty), v
}

// calledBy is v, with the name that it was found by.
func (c Ctx) calledBy(v, key Value, ty VData) Value {
	k := c.World.keyType
	for _, n := range []string{"Name", "Namespace"} {
		if x, _ := part(v, ty, "ObjectMeta", n); x != nil {
			v = with(v, ty, structField(k.D, k.Args, k.D.field(n), key), "ObjectMeta", n)
		}
	}
	return v
}

// createOrUpdate does what the func of that name does: get the object, call f, and write it.
func (c Ctx) createOrUpdate(e *Call, args []argument, patch bool, then func(Ctx, []Value) Term) Term {
	at := e.Pos()
	lit := c.litOf(args[3].Expr)
	if lit == nil {
		fail(args[3].Expr.Pos(), "with settles, this needs a func literal, or the name of a checked func")
	}
	errType := Value(VPrim{Op: "error"})
	scope := c
	k := c.closure(lit, &scope)
	return c.effect(args[2].Expr, nil, func(c Ctx, t Term, _ Value) Term {
		ptr := eval(c.Env, t)
		v, _, ty := c.object(ptr)
		if ty == nil {
			fail(at, "it isn't known here what kind of object this is, so nobody can say whether the cluster still matches")
		}
		if i := c.find(ptr); c.Held[i].Read {
			fail(at, "this writes to an object that is only borrowed here")
		}
		key := c.keyOf(v, *ty)
		return c.get(c, at, key, ptr, func(c Ctx, err Value) Term {
			there := equal(c.level(), err, null(errType))
			if !there && (!c.World.good || c.careful()) {
				missing := c.errorOf("IsNotFound", err)
				c.Last = []Value{VPrim{Op: "string"}, errType}
				other := c.assume(missing, false).hidden("op", VPrim{Op: "string"})
				then(other, []Value{other.Env[other.level()-1], err})
				c = c.assume(missing, true)
			}
			return c.runs(k, at, nil, func(c Ctx, out []Value) Term {
				finish := func(c Ctx, err Value) Term {
					c = c.hidden("op", VPrim{Op: "string"})
					op := c.Env[c.level()-1]
					c.Last = []Value{VPrim{Op: "string"}, errType}
					return then(c, []Value{op, err})
				}
				ok := prim("same", out[0], null(errType))
				if !c.proves(ok) {
					finish(c.assume(ok, false), out[0])
					if c.proves(negate(ok)) {
						return done
					}
					c = c.assume(ok, true)
				}
				what := "Create"
				if there {
					what = "Update"
				}
				w, ptr := c.request(c, at, what, ptr)
				if w == nil {
					return finish(c, null(errType))
				}
				if patch { // it only sends what f changed, whatever the version is
					if c.World.good {
						w.obj = with(w.obj, w.ty, VLit{""}, "ObjectMeta", "ResourceVersion")
					} else if what == "Update" {
						fail(at, "CreateOrPatch isn't supported with settles for now, because a patch doesn't say which version it is for. Use CreateOrUpdate")
					}
				}
				if !c.proves(sameKey(c.World.keyType, w.key, key)) {
					fail(at, "the func can't change the name or the namespace of the object")
				}
				again := c.wakesFor(*w)
				return c.ask(*w, errType, func(c Ctx, err, left Value) Term {
					return finish(c.putAt(ptr, left).mayFail(at, err, again...), err)
				})
			})
		})
	})
}

// inline checks the body of a func of this package where it's called, so that its contract
// doesn't have to say what it does to the cluster.
func (c Ctx) inline(e *Call, g *Global, id *Ident, want []Value, then func(Ctx, []Value) Term) (Term, bool) {
	d := g.Decl
	simple := len(d.TParams) == 0 && !d.Any && !d.Rest && c.Nested < 20
	var ty Value = g.Type
	for range d.TParams {
		ty = nil
	}
	for _, p := range d.Params {
		if pi, ok := ty.(VPi); ok {
			if p.Name == "_" || p.Name == "" || lends(pi.Dom) && borrowed(d, p.Name) != "" || callsOf(d, p.Name) != nil {
				simple = false
			}
			ty = pi.Cod(VLit{false})
		}
	}
	call := c.method(e)
	if !simple || len(call.Args) != len(d.Params) {
		if c.writesCluster(d.Body, nil) {
			fail(id.At, "%s writes to the cluster, and with settles it can't be checked here. It may have no slices or maps that are lent to it, no func that it calls, and no type parameters, and it can't call itself", id.Name)
		}
		return nil, false
	}
	c.classicGo(d)
	c.findBoxes(d)
	none := Ctx{Checker: c.Checker}
	k := &closure{scope: &none, lit: &FuncLit{Type: &FuncType{At: d.At, Params: d.Params, Result: &Results{At: d.At, List: resultsOf(d)}}, Body: d.Body}}
	ty = g.Type
	for range d.Params {
		pi := ty.(VPi)
		k.params = append(k.params, pi.Dom)
		ty = pi.Cod(VLit{false})
	}
	k.results = results(ty)
	if want != nil && len(want) != len(k.results) {
		fail(e.Pos(), "%s has %s, and %d needed here", id.Name, plural(len(k.results), "result"), len(want))
	}
	var from func(c Ctx, i int, out []Value) Term
	from = func(c Ctx, i int, out []Value) Term {
		if i == len(call.Args) {
			c.Nested++
			return c.runs(k, e.Pos(), out, func(c Ctx, vals []Value) Term {
				c.Nested--
				vals = c.fitResults(e, vals, want, k.results)
				c.Last = k.results
				return then(c, vals)
			})
		}
		if isIface(k.params[i]) {
			in := c
			in.Lending = claimsOf(d.Requires, d.Params[i].Name)
			return from(c, i+1, append(out[:i:i], eval(c.Env, in.arg(argument{Expr: call.Args[i]}, k.params[i]))))
		}
		return c.effect(c.named(call.Args[i]), k.params[i], func(c Ctx, t Term, _ Value) Term {
			return from(c, i+1, append(out[:i:i], eval(c.Env, t)))
		})
	}
	return from(c, 0, nil), true
}

func resultsOf(d *Decl) []Param {
	out := slices.Clone(d.Results)
	for i := range out {
		if out[i].Name == "" {
			out[i].Name = "_"
		}
	}
	return out
}

// writesCluster goes by names: whether some code may write to the cluster.
func (ck *Checker) writesCluster(n any, looked map[*Decl]bool) (found bool) {
	if looked == nil {
		looked = map[*Decl]bool{}
	}
	visit(n, func(n any) {
		call, ok := n.(*Call)
		if !ok || found {
			return
		}
		name := ""
		switch f := call.Fn.(type) {
		case *Ident:
			name = f.Name
		case *Sel:
			name = f.Name
		}
		switch name[strings.LastIndex(name, ".")+1:] {
		case "":
			return
		case "Create", "Update", "Delete", "Patch", "DeleteAllOf", "Apply", "CreateOrUpdate", "CreateOrPatch":
			found = true
			return
		}
		for full, g := range ck.Globals {
			if g.Decl != nil && g.Decl.Body != nil && !looked[g.Decl] && (full == name || strings.HasSuffix(full, "."+name)) {
				looked[g.Decl] = true
				found = found || ck.writesCluster(g.Decl.Body, looked)
			}
			if g.Decl != nil && g.Decl.Body == nil && (full == name || strings.HasSuffix(full, "."+name)) {
				_, makes := ck.outsideFacts(g)
				found = found || makes
			}
		}
	})
	return found
}

// ---- What wakes a controller

// waking says whose Reconcile is called when an object of some kind changes.
type waking struct {
	all   bool // whoever a func of the controller says, and that is believed
	owner bool // its owner: Owns
	name  bool // the one with the same name and namespace: EnqueueRequestForObject
}

// missesSome reports whether there are changes that wake nobody, or somebody else.
func (w *world) missesSome() bool {
	for _, k := range w.wakes {
		if !k.all {
			return true
		}
	}
	return false
}

// noticedAt says that a change of what is in m at this key wakes the controller.
func (c Ctx) noticedAt(m, key Value, ty VData) Value {
	t := c.World.keyType
	return c.noticedIn(prim("has", m, key, t), prim("get", m, key, t), key, ty)
}

func (c Ctx) noticedIn(has, v, key Value, ty VData) Value {
	k := c.World.wakes[ty.D.Name]
	if k.all {
		return VLit{true}
	}
	var out Value = VLit{false}
	if k.owner {
		out = both(has, c.isControlled(v, ty))
	}
	if k.name {
		out = either(out, c.isKey(key))
	}
	return out
}

// handlerOf says what the second argument of Watches does.
func (c Ctx) handlerOf(e Expr) waking {
	if _, ok := e.(*Call); ok {
		return waking{all: true}
	}
	if a, ok := e.(*AddressOf); ok {
		if lit, ok := a.X.(*StructLit); ok {
			own := waking{all: true}
			try(func() {
				t, _ := c.infer(lit.Type)
				if d, ok := eval(nil, t).(VData); ok && shortName(d.D.Name) == "EnqueueRequestForObject" {
					own = waking{name: true}
				}
			})
			return own
		}
	}
	return waking{name: true} // something in a variable: the least that it can be
}

// wakes looks for the builder that says when Reconcile is called.
func (ck *Checker) wakes(w *world, at token.Pos) {
	in := Ctx{Checker: ck}
	for _, d := range ck.Decls {
		if d.Std || d.Body == nil {
			continue
		}
		visit(d.Body, func(n any) {
			call, ok := n.(*Call)
			if !ok || len(call.Args) == 0 {
				return
			}
			sel, ok := call.Fn.(*Sel)
			if !ok || sel.Name != "For" && sel.Name != "Owns" && sel.Name != "Watches" {
				return
			}
			a, ok := call.Args[0].(*AddressOf)
			if !ok {
				return
			}
			lit, ok := a.X.(*StructLit)
			if !ok {
				return
			}
			try(func() {
				t, _ := in.infer(lit.Type)
				if d, ok := eval(nil, t).(VData); ok {
					k := w.wakes[d.D.Name]
					switch more := (waking{}); sel.Name {
					case "For":
						k.all = true
					case "Owns":
						k.owner = true
					default:
						if len(call.Args) > 1 {
							more = in.handlerOf(call.Args[1])
						}
						k = waking{k.all || more.all, k.owner || more.owner, k.name || more.name}
					}
					w.wakes[d.D.Name] = k
				}
			})
		})
	}
	if _, ok := w.wakes[w.site.D.Name]; !ok {
		fail(at, "nothing calls this Reconcile when a %s changes. The checker looks for  For(&%s{})  in a checked func of this package, such as SetupWithManager", w.site.D.Name, w.site.D.Name)
	}
}

func (ck *Checker) allWatched(w *world) {
	for name, at := range w.reads {
		if _, ok := w.wakes[name]; !ok {
			fail(at, "this reads a %s, and nothing calls Reconcile again when that changes. If it's one that the controller makes, add  Owns(&%s{})  to its builder, and otherwise  Watches(&%s{}, ...)", name, name, name)
		}
	}
	for i := range w.all.D.Names {
		name := eval(w.all.Args, w.all.D.Cons[0].Fields[i]).(VPrim).Args[1].(VData).D.Name
		if _, ok := w.wakes[name]; !ok {
			fail(w.decl.Settles.Pos(), "%s is about a %s, and nothing calls Reconcile again when that changes. Add  Owns(&%s{})  to the builder", w.match.Decl.Name, name, name)
		}
	}
}
