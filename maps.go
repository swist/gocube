package main

// maps.go: maps.
//
// In the theory a map is a value, like a slice, and it knows which keys it has. m[k] = v
// makes a new one, that differs from m in what it has at k:
//
//	put(m, k, v)    m with v at k
//	delete(m, k)    m without k
//
// That's right as long as nobody else can see m change. So the rules are those of slices:
// a func can write to a map that it made, until that is used as a value. It can borrow one
// with reads(m) and owns(m). And if some func writes to a map in a field, then nobody can
// take the map out of that field. Whoever owns the struct may write to it.
//
// every(m, func(k K, v V) bool { ... }) says something about all keys. It only exists in
// contracts. The prover uses it for the keys that come up. To prove it, it takes a key
// that nothing is known about.

import (
	"go/token"
)

type (
	MapType struct { // map[Key]Elem
		At        token.Pos
		Key, Elem Expr
	}
	MapLit struct { // map[K]V{k: v}
		Ty         Value // or its type, if that isn't written here
		Type       *MapType
		Keys, Vals []Expr
	}
	Visit struct { // the start of a round of a range over a map
		Over       Expr
		Key, Value *Ident // may be nil
	}
	Ellipsis struct { // ...T, as the type of the last parameter
		At   token.Pos
		Elem Expr
	}
)

func (e *MapType) Pos() token.Pos  { return e.At }
func (e *MapLit) Pos() token.Pos   { return e.Type.At }
func (e *Ellipsis) Pos() token.Pos { return e.At }

func isMap(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && p.Op == "map"
}

// lends reports whether a contract can say who may write to the elements of a ty.
func lends(ty Value) bool { return isSlice(ty) || isMap(ty) }

func isNil(e Expr) bool {
	id, ok := e.(*Ident)
	return ok && id.Name == "nil"
}

// ---- In the theory
//
// Each operation carries the type of the keys, to know when two are equal.
//
//	none(K)  empty(K)          nil, and a map without keys
//	put(m, k, v, K)
//	del(m, k, K)
//	made(m)                    m isn't nil
//	has(m, k, K)               m has the key k
//	get(m, k, K)               what is there. It means nothing if there is no such key
//	every(m, func(k)(v), K)    also for slices, where K is int
//	alike(m, n, K, V)          the same map. The prover looks at each key

func isTable(p VPrim) bool {
	switch p.Op {
	case "none", "empty", "put", "del":
		return true
	}
	return false
}

// sameKey is k == j, for keys and what they lead to, of type ty.
func sameKey(ty, k, j Value) Value {
	switch t := ty.(type) {
	case VPrim:
		if isNum(t) {
			return prim("==", k, j)
		}
		if t.Op == "bool" {
			return choose(k, func() Value { return j }, func() Value { return negate(j) })
		}
		if t.Op == "[]" || t.Op == "array" {
			return prim("same", k, j, t.Args[0])
		}
	case VData:
		if !t.D.Struct {
			break
		}
		var all []Value
		for i, f := range t.D.Cons[0].Fields {
			all = append(all, sameKey(eval(t.Args, f), structField(t.D, t.Args, i, k), structField(t.D, t.Args, i, j)))
		}
		return both(all...)
	}
	return prim("same", k, j)
}

// mapPrim works out an operation on a map, or returns nil if there is nothing to do.
func mapPrim(op string, args []Value) Value {
	switch op {
	case "made", "has", "get", "len":
	default:
		return nil
	}
	for i, a := range args[:min(2, len(args))] {
		if c, ok := a.(VIf); ok {
			in := func(v Value) func() Value {
				return func() Value {
					inner := append([]Value(nil), args...)
					inner[i] = v
					return prim(op, inner...)
				}
			}
			return choose(c.Cond, in(c.Then), in(c.Else))
		}
	}
	m, ok := args[0].(VPrim)
	if !ok || !isTable(m) {
		return nil
	}
	yes, no := VLit{true}, VLit{false}
	size := func(change int64, ifThere bool) Value { // changes the length if the key is there, or if it isn't
		old := prim("len", m.Args[0])
		there, absent := func() Value { return old }, func() Value { return prim("+", old, VLit{change}) }
		if ifThere {
			there, absent = absent, there
		}
		return choose(prim("has", m.Args[0], m.Args[1], m.Args[len(m.Args)-1]), there, absent)
	}
	switch m.Op {
	case "none", "empty":
		switch op {
		case "made":
			return VLit{m.Op == "empty"}
		case "has":
			return no
		case "len":
			return VLit{int64(0)}
		}
	case "put":
		switch op {
		case "made":
			return yes
		case "has":
			return choose(sameKey(m.Args[3], args[1], m.Args[1]), func() Value { return yes }, func() Value { return prim("has", m.Args[0], args[1], args[2]) })
		case "get":
			return choose(sameKey(m.Args[3], args[1], m.Args[1]), func() Value { return m.Args[2] }, func() Value { return prim("get", m.Args[0], args[1], args[2]) })
		case "len":
			return size(1, false)
		}
	case "del":
		switch op {
		case "made":
			return prim("made", m.Args[0])
		case "has":
			return choose(sameKey(m.Args[2], args[1], m.Args[1]), func() Value { return no }, func() Value { return prim("has", m.Args[0], args[1], args[2]) })
		case "get":
			return prim("get", m.Args[0], args[1], args[2])
		case "len":
			return size(-1, true)
		}
	}
	return nil
}

// keyOf gives the type of the keys, if one of these is a map that was put together here.
func keyOf(maps ...Value) Value {
	for _, m := range maps {
		if p, ok := m.(VPrim); ok && isTable(p) {
			return p.Args[len(p.Args)-1]
		}
	}
	return nil
}

// agree says that two maps are both nil or both not, and have the same at k. If that
// goes for every k, they are alike.
func agree(alike VPrim, k Value) Value {
	a, b, ty := alike.Args[0], alike.Args[1], alike.Args[2]
	has := prim("has", a, k, ty)
	return both(
		sameKey(vBool, prim("made", a), prim("made", b)),
		sameKey(vBool, has, prim("has", b, k, ty)),
		implies(has, sameKey(alike.Args[3], prim("get", a, k, ty), prim("get", b, k, ty))),
	)
}

// typedSame adds the type of the elements to every same in v, which compares slices.
func typedSame(v, elem Value) Value {
	switch v := v.(type) {
	case VIf:
		return choose(v.Cond, func() Value { return typedSame(v.Then, elem) }, func() Value { return typedSame(v.Else, elem) })
	case VPrim:
		return VPrim{Op: v.Op, Args: append(v.Args[:2:2], elem)}
	}
	return v
}

// differ says that two slices have different lengths, or something else at k.
func differ(same VPrim, k Value) Value {
	a, b := same.Args[0], same.Args[1]
	return either(negate(prim("==", prim("len", a), prim("len", b))),
		both(prim("<=", VLit{int64(0)}, k), prim("<", k, prim("len", a)), negate(sameKey(same.Args[2], prim("at", a, k), prim("at", b, k)))))
}

// equalMaps compares two maps, of which one was put together here.
func equalMaps(level int, a, b Value) bool {
	ty := keyOf(a, b)
	for _, op := range []string{"made", "len"} {
		if !equal(level, prim(op, a), prim(op, b)) {
			return false
		}
	}
	k := VVar{level, "k"}
	has := prim("has", a, k, ty)
	if !equal(level+1, has, prim("has", b, k, ty)) {
		return false
	}
	if l, ok := has.(VLit); ok && l.V == false {
		return true
	}
	return equal(level+1, prim("get", a, k, ty), prim("get", b, k, ty))
}

// ---- Types and values

// mapType checks map[K]V.
func (c Ctx) mapType(e *MapType) (Term, Value) {
	k, _ := c.typ(e.Key)
	v, l := c.typ(e.Elem)
	if !isKey(eval(c.Env, k)) && c.bound(eval(c.Env, k)) != comparable {
		fail(e.Key.Pos(), "%s can't be the type of a key here. Only numbers, bools, strings, pointers and structs of those can", c.show(eval(c.Env, k)))
	}
	return TPrim{Op: "map", Args: []Term{k, v}}, VUniv{Level: l}
}

// isKey reports whether Go's == on this type is that of the theory. An error doesn't
// work: looking one up panics if it holds something that can't be compared.
func isKey(ty Value) bool {
	switch t := ty.(type) {
	case VPrim:
		return isNum(t) || t.Op == "bool" || t.Op == "string" || t.Op == "*"
	case VData:
		if !t.D.Struct || t.D.Mutex != "" || t.D.Partial {
			return false
		}
		for _, f := range t.D.Cons[0].Fields {
			if !isKey(eval(t.Args, f)) {
				return false
			}
		}
		return true
	}
	return false
}

// mapLit checks map[K]V{k: v}. Go puts them in one after the other.
func (c Ctx) mapLit(e *MapLit) (Term, Value) {
	var ty VPrim
	if e.Ty != nil {
		ty = e.Ty.(VPrim)
	} else {
		t, _ := c.mapType(e.Type)
		ty = eval(c.Env, t).(VPrim)
	}
	m := prim("empty", ty.Args[0])
	for i := range e.Keys {
		k, v := eval(c.Env, c.check(e.Keys[i], ty.Args[0])), eval(c.Env, c.check(e.Vals[i], ty.Args[1]))
		m = prim("put", m, k, v, ty.Args[0])
	}
	return c.quote(m), ty
}

// lookUp gives the parts of m[k]: whether the key is there, and the value. For a key that
// isn't there Go gives the zero value, so the type must have one, unless the key is there
// for sure.
func (c Ctx) lookUp(m Value, ty VPrim, key Expr) (has, v Value) {
	k := eval(c.Env, c.check(key, ty.Args[0]))
	has = prim("has", m, k, ty.Args[0])
	got := func() Value { return prim("get", m, k, ty.Args[0]) }
	zero := c.zero(ty.Args[1])
	if zero == nil {
		c.mustProve(key.Pos(), "that this key is there, and "+c.show(ty.Args[1])+" has no zero value that is allowed", has)
		return has, got()
	}
	return has, choose(has, got, func() Value { return zero })
}

// mapIndex recognises m[k], where m is a map.
func (c Ctx) mapIndex(e Expr) (*Call, VPrim) {
	call, ok := e.(*Call)
	if !ok || !call.Bracket || len(call.Args) != 1 {
		return nil, VPrim{}
	}
	switch call.Fn.(type) {
	case *Ident, *Sel, *Known:
	default:
		return nil, VPrim{}
	}
	c.Uses, c.Need = nil, nil
	var ty Value
	if try(func() { _, ty = c.peek(call.Fn) }) != nil || !isMap(ty) {
		return nil, VPrim{}
	}
	return call, ty.(VPrim)
}

// commaOk handles v, ok := m[k].
func (c Ctx) commaOk(s *Assign, call *Call, next func(Ctx) Term) Term {
	t, ty := c.peek(call.Fn)
	var has, v Value
	if s.Names[0].Name == "_" {
		has = prim("has", eval(c.Env, t), eval(c.Env, c.check(call.Args[0], ty.(VPrim).Args[0])), ty.(VPrim).Args[0])
	} else {
		c.infer(call) // makes sure that the value may be taken out
		has, v = c.lookUp(eval(c.Env, t), ty.(VPrim), call.Args[0])
	}
	return c.commaPair(s, v, has, ty.(VPrim).Args[1], next)
}

// commaPair goes on after v, ok := e. If the first name is _, v may be nil.
func (c Ctx) commaPair(s *Assign, v, ok, ty Value, next func(Ctx) Term) Term {
	vals, types := []Value{v, ok}, []Value{ty, vBool}
	out, fresh := c, false
	var terms []Term
	for i, id := range s.Names {
		if id.Name == "_" {
			continue
		}
		old := c.lookup(id.Name)
		define := s.Define && (old < 0 || c.Locals[old].ID < c.Scope)
		l := c.target(id, define)
		if define {
			fresh = true
			l.Type, l.ID = types[i], out.level()
		}
		if !equal(c.level(), l.Type, types[i]) {
			fail(id.At, "type mismatch\n    have  %s\n    want  %s", c.show(types[i]), c.show(l.Type))
		}
		terms = append(terms, c.quote(vals[i]))
		out = out.add(l, vals[i])
	}
	if s.Define && !fresh {
		fail(s.At, "there is no new variable on the left, so use = instead")
	}
	return TLet{terms, next(out)}
}

// ---- Writing

// put gives the map after m[k] = v. Go panics if m is nil.
func (c Ctx) putKey(at token.Pos, m Value, ty VPrim, k, v Value) Value {
	c.mustProve(at, "that this map isn't nil, because writing to that would panic", prim("made", m))
	return prim("put", m, k, v, ty.Args[0])
}

// newMap goes on with another value for the map at a place.
func (c Ctx) newMap(place Expr, m Value, next func(Ctx) Term) Term {
	then := func(c Ctx) Term {
		return next(c.assume(prim("<=", VLit{int64(0)}, prim("len", m)), true)) // so the length didn't wrap around
	}
	if id, ok := place.(*Ident); ok {
		return c.newValue(c.lookup(id.Name), m, then)
	}
	return c.put(place, c.quote(m), then)
}

// deleteCall handles delete(m, k).
func (c Ctx) deleteCall(e *Call, next func(Ctx) Term) Term {
	if len(e.Args) != 2 {
		fail(e.Pos(), "delete needs a map and a key")
	}
	place := e.Args[0]
	t, ty := c.peek(place)
	if !isMap(ty) {
		fail(place.Pos(), "delete needs a map, but this has type %s", c.show(ty))
	}
	c.mayWriteMap(place)
	k := eval(c.Env, c.check(e.Args[1], ty.(VPrim).Args[0]))
	return c.newMap(place, prim("del", eval(c.Env, t), k, ty.(VPrim).Args[0]), next)
}

// isClone reports whether e is a call of maps.Clone.
func isClone(e *Call) bool {
	if e.Bracket || len(e.Args) != 1 {
		return false
	}
	if id, ok := e.Fn.(*Ident); ok {
		return id.Name == "maps.Clone"
	}
	sel, ok := e.Fn.(*Sel)
	return ok && sel.Name == "Clone" && isIdent(sel.X, "maps")
}

// cloneCall handles maps.Clone(m). In the theory a map is a value, so a copy of m is m. That
// nobody else has the copy is up to isNew. What is in the map isn't copied, so it can't be
// something that has memory of its own.
func (c Ctx) cloneCall(e *Call) (Term, Value) {
	if g := c.Globals["maps.Clone"]; g == nil || g.Decl == nil || !g.Decl.Std || !isClone(e) || c.lookup("maps") >= 0 {
		return nil, nil
	}
	m, ty := c.peek(e.Args[0])
	if !isMap(ty) {
		fail(e.Pos(), "maps.Clone needs a map, but this has type %s", c.show(ty))
	}
	if elem := ty.(VPrim).Args[1]; !decidable(elem) || isMap(elem) {
		fail(e.Pos(), "maps.Clone only works here for maps of numbers, bools or strings, because the rest of what is in it isn't copied")
	}
	return m, ty
}

// mayWriteMap makes sure that nobody else sees the map at a place change.
func (c Ctx) mayWriteMap(place Expr) {
	switch p := place.(type) {
	case *Ident:
		c.writable(p, "write to")
	case *Sel, *Deref:
		c.mayWrite(p)
	default:
		fail(place.Pos(), "only a map in a variable or a field can be changed")
	}
}

// handedOver reports whether e is a slice or a map that was made here, and that nobody uses
// before or after this. Whoever gets it is the only one to have it.
func (c Ctx) handedOver(e Expr) bool {
	if isNew(e) {
		return true
	}
	id, ok := e.(*Ident)
	if !ok {
		return false
	}
	i := c.lookup(id.Name)
	if i < 0 || i < c.Literal {
		return false
	}
	l := c.Locals[i]
	if !l.New || c.Locals[l.ID].Result || l.Borrow != "" || c.escaped(id, l.At).IsValid() || c.usedAfter(id, l.At).IsValid() {
		return false
	}
	if v := l.View; v != nil {
		if v.ptr != nil || v.dead != "" || try(func() { c.unshared(id.At, v.id) }) != nil {
			return false
		}
		l = c.Locals[c.current(v.id)]
		if !l.Hidden && c.usedAfter(&Ident{At: id.At, Name: l.Name}, l.At).IsValid() {
			return false
		}
	}
	c.Given[l.At] = id.At // who comes to it another way finds this
	return true
}

// usedAfter finds a use of a variable that may come after the one at id. It is id itself if
// that runs more than once.
func (c Ctx) usedAfter(id *Ident, declared token.Pos) (found token.Pos) {
	said := map[any]bool{} // func literals in contracts, which run only there
	saying := func(es ...Expr) {
		for _, e := range es {
			visit(e, func(n any) { said[n] = true })
		}
	}
	var walk func(n any, again bool)
	walk = func(n any, again bool) {
		switch n := n.(type) {
		case *Ident:
			if n.Name == id.Name && (again || n.At > id.At) && !found.IsValid() {
				found = n.At
			}
			return
		case *For:
			again = again || n.At <= id.At && id.At <= n.Body.End && declared < n.At
			saying(n.Invariants...)
		case *Assert:
			saying(n.X)
		case *Routine:
			again = true
		case *FuncLit:
			again = again || !said[n]
		case *Promise:
			return
		case *StructLit: // not the names of the fields
			for _, v := range n.Values {
				walk(v, again)
			}
			return
		}
		children(n, func(m any) { walk(m, again) })
	}
	walk(c.Body, false)
	return found
}

// ---- Going through a map

// rangeMap handles for k, v := range m. The order is different each time, so a pure func
// can't do it. In each round there is some key that the map has at that moment.
func (c Ctx) rangeMap(s *Range, next func(Ctx) Term) Term {
	if !c.Owner {
		fail(s.Loop.At, "a map is gone through in another order each time, so only a checked func can do that")
	}
	c.staysTheSame(s)
	c.Cells++
	more := VPrim{Op: opaque + "more " + c.show(VLit{int64(c.Cells)})}
	loop := *s.Loop
	loop.Cond = &Known{s.Loop.At, more, vBool}
	body := *loop.Body
	body.List = []Stmt{&Visit{s.Over, s.Key, s.Value}, loop.Body}
	loop.Body = &body
	return c.stmts([]Stmt{&loop}, next)
}

// staysTheSame makes sure that a loop goes through one map all the time. Its keys may
// change. But if the variable or the field gets another map, Go goes on with the old one.
func (c Ctx) staysTheSame(s *Range) {
	body := s.Loop.Body
	refuse := func(at token.Pos, name string) {
		fail(at, "%s may get another map while this loop goes through the old one", name)
	}
	names := map[string]bool{}
	x := s.Over
	for {
		if f, ok := x.(*Sel); ok {
			names[f.Name] = true
			x = f.X
			continue
		}
		break
	}
	if len(names) > 0 && c.writes(body.List) {
		for n := range names {
			if c.Replaced[n] || c.Replaced["*"] {
				refuse(s.Over.Pos(), n)
			}
		}
	}
	root, ok := x.(*Ident)
	if !ok {
		if _, known := x.(*Known); !known && len(names) > 0 {
			fail(s.Over.Pos(), "give this map a name first, to go through it")
		}
		return
	}
	visit(body, func(n any) {
		if a, ok := n.(*Assign); ok {
			for _, id := range a.Names {
				if id.Name == root.Name {
					refuse(id.At, root.Name)
				}
			}
		}
	})
}

// visitKey starts a round.
func (c Ctx) visitKey(s *Visit, next func(Ctx) Term) Term {
	t, ty := c.peek(s.Over)
	m, key, elem := eval(c.Env, t), ty.(VPrim).Args[0], ty.(VPrim).Args[1]
	name := "some key"
	if s.Key != nil && s.Key.Name != "_" {
		name = s.Key.Name
	}
	c = c.hidden(name, key)
	k := c.Env[c.level()-1]
	c = c.assume(prim("has", m, k, key), true)
	if s.Value != nil && s.Value.Name != "_" && c.hasGrowing(elem) {
		fail(s.Value.At, "this would copy a %s, which has a slice or a map that changes", c.show(elem))
	}
	for i, id := range []*Ident{s.Key, s.Value} {
		if id == nil || id.Name == "_" {
			continue
		}
		l := c.target(id, true)
		l.ID = c.level()
		if l.Type = key; i == 0 {
			c = c.add(l, k)
			continue
		}
		l.Type = elem
		c = c.add(l, prim("get", m, k, key))
	}
	return next(c)
}

// replacing finds the fields that some func gives another value, as in s.m = make(...). A
// "*" stands for all fields.
func (ck *Checker) replacing(decls []*Decl) {
	for _, d := range decls {
		if d.Body == nil {
			continue
		}
		visit(d.Body, func(n any) {
			switch n := n.(type) {
			case *Store:
				ck.touches(n.Place)
			case *AddressOf:
				ck.touches(n.X)
			}
			if s, ok := n.(*Store); ok {
				switch p := s.Place.(type) {
				case *Sel:
					ck.Replaced[p.Name] = true
				case *Deref:
					ck.Replaced["*"] = true
				}
			}
		})
	}
}

func (ck *Checker) touches(place Expr) {
	if ck.Touched == nil {
		ck.Touched = map[string]bool{}
	}
	if d, ok := place.(*Deref); ok {
		place = d.X
	}
	visit(place, func(n any) {
		if s, ok := n.(*Sel); ok {
			ck.Touched[s.Name] = true
		}
	})
}

// ---- In contracts

// specCall handles every, put and delete, which are values in a contract.
func (c Ctx) specCall(e *Call) (Term, Value) {
	id, ok := e.Fn.(*Ident)
	if !ok || e.Bracket || c.lookup(id.Name) >= 0 || c.Globals[id.Name] != nil {
		return nil, nil
	}
	switch id.Name {
	case "every":
		if !c.Spec && c.Pure {
			fail(id.At, "every is only for contracts. In code, use a loop")
		}
		return c.every(e), vBool
	case "put":
		if !c.Spec {
			return nil, nil
		}
		if len(e.Args) != 3 {
			fail(id.At, "put needs a map, a key and a value")
		}
	case "delete":
		if !c.Spec {
			fail(id.At, "delete has no result, so it needs a line of its own")
		}
		if len(e.Args) != 2 {
			fail(id.At, "delete needs a map and a key")
		}
	default:
		return nil, nil
	}
	t, ty := c.peek(e.Args[0])
	if !isMap(ty) {
		fail(e.Args[0].Pos(), "%s needs a map, but this has type %s", id.Name, c.show(ty))
	}
	m, p := eval(c.Env, t), ty.(VPrim)
	k := eval(c.Env, c.check(e.Args[1], p.Args[0]))
	if id.Name == "delete" {
		return c.quote(prim("del", m, k, p.Args[0])), ty
	}
	return c.quote(prim("put", m, k, eval(c.Env, c.check(e.Args[2], p.Args[1])), p.Args[0])), ty
}

func (c Ctx) every(e *Call) Term {
	const how = "write every(m, func(k K, v V) bool { return ... })"
	if len(e.Args) != 2 {
		fail(e.Pos(), how)
	}
	f, ok := e.Args[1].(*FuncLit)
	if !ok || len(f.Type.Params) != 2 || len(f.Body.List) != 1 {
		fail(e.Args[1].Pos(), how)
	}
	ret, ok := f.Body.List[0].(*Return)
	if !ok || ret.X == nil {
		fail(e.Args[1].Pos(), how)
	}
	t, ty := c.peek(e.Args[0])
	var key, elem Value = vInt, nil
	switch {
	case isMap(ty):
		key, elem = ty.(VPrim).Args[0], ty.(VPrim).Args[1]
	case isSlice(ty):
		elem = ty.(VPrim).Args[0]
	default:
		fail(e.Args[0].Pos(), "every needs a map or a slice, but this has type %s", c.show(ty))
	}
	xs := eval(c.Env, t)
	in := c
	for i, want := range []Value{key, elem} {
		p := f.Type.Params[i]
		d, _ := c.typ(p.Type)
		if got := eval(c.Env, d); !equal(c.level(), got, want) {
			fail(p.Type.Pos(), "parameter type mismatch\n    have  %s\n    want  %s", c.show(got), c.show(want))
		}
		if p.Name != "_" {
			c.noShadow(p.Name, p.Type.Pos())
		}
		in = in.bind(p.Name, want)
	}
	if r, _ := c.typ(f.Type.Result); !equal(c.level(), eval(c.Env, r), vBool) {
		fail(f.Type.Result.Pos(), how)
	}
	k := in.Env[c.level()]
	in = in.assume(isElement(isMap(ty), xs, k, key), true)
	in = in.assume(prim("same", in.Env[c.level()+1], element(isMap(ty), xs, k, key)), true)
	return TPrim{Op: "every", Args: []Term{t, TLam{f.Type.Params[0].Name, TLam{f.Type.Params[1].Name, in.check(ret.X, vBool)}}, c.quote(key), TLit{isMap(ty)}}}
}

// isElement says that k is a key of the map xs, or an index of the slice xs.
func isElement(table bool, xs, k, key Value) Value {
	if table {
		return prim("has", xs, k, key)
	}
	return both(prim("<=", VLit{int64(0)}, k), prim("<", k, prim("len", xs)))
}

func element(table bool, xs, k, key Value) Value {
	if table {
		return prim("get", xs, k, key)
	}
	return prim("at", xs, k)
}

// ---- For the prover

// instance is what every says about the key k.
func instance(e VPrim, k Value) Value {
	table := e.Args[3].(VLit).V.(bool)
	return implies(isElement(table, e.Args[0], k, e.Args[2]), apply(apply(e.Args[1], k), element(table, e.Args[0], k, e.Args[2])))
}

// asKey is a key that comes up in what is known, and its type.
type asKey struct{ k, ty Value }

// keysIn adds the keys that v looks up to known.
func keysIn(level int, v Value, known []asKey) []asKey {
	add := func(k, ty Value) {
		for _, x := range known {
			if equal(level, x.ty, ty) && equal(level, x.k, k) {
				return
			}
		}
		known = append(known, asKey{k, ty})
	}
	switch v := v.(type) {
	case VPrim:
		for _, a := range v.Args {
			known = keysIn(level, a, known)
		}
		switch v.Op {
		case "has", "get":
			add(v.Args[1], v.Args[2])
		case "at":
			add(v.Args[1], vInt)
		}
	case VCon:
		for _, a := range v.Args {
			known = keysIn(level, a, known)
		}
	case VElim:
		known = keysIn(level, v.X, known)
	}
	return known
}
