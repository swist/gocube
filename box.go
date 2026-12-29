package main

// box.go: variables that something points to.
//
//	v := Vertex{3, 4}
//	v.Scale(10)       // needs a pointer, so it's (&v).Scale(10)
//	p := &v
//	p.X = 1           // and now v.X is 1
//
// The rest of the checker takes a variable for a name of a value, which is much simpler
// than memory. That doesn't work for v. So v becomes a pointer to new memory instead, as
// if this was written:
//
//	v := new(Vertex{3, 4})
//	v.Scale(10)
//	p := v
//	p.X = 1
//
// Go's compiler does the same. Which variables need it is only known once their type is, so
// this happens when the checker gets to the declaration. What comes out of `erase` is made
// from the source, so it doesn't change.

import (
	"go/token"
	"reflect"
	"slices"
)

// boxVar is a variable that may need a box.
type boxVar struct {
	name    string
	at      token.Pos
	addr    token.Pos       // where its address is taken, if that is said with &
	methods map[string]bool // those that are called on it
	into    []*[]Stmt       // for a parameter and the like: copy it to a new variable here
	whole   bool            // it's the address of all of it, and not only of a part
	why     string          // or why that can't be done
	uses    []func()        // turn each use of it into one through a pointer
	done    bool

	mutex    bool // it has a mutex, so it's made as a pointer to start with
	replaced int  // how many of uses are done
}

type boxer struct {
	global map[*boxVar]bool // only these need one, see globals.go
	ck     *Checker
	scopes []map[string]*boxVar
	all    []*boxVar
	vars   map[*Ident]*boxVar // by declaration
	later  []func()
	called *Sel // the x.M of the call that is being looked at
}

// boxes finds the variables of d that may need a box.
func (ck *Checker) findBoxes(d *Decl) {
	if d.Body == nil || d.Boxed {
		return
	}
	d.Boxed = true
	if ck.Boxes == nil {
		ck.Boxes = map[*Ident]*boxVar{}
	}
	b := &boxer{ck: ck, vars: ck.Boxes}
	b.open()
	for _, p := range d.Params {
		v := b.declare(p.Name, p.Type.Pos())
		if _, pointer := p.Type.(*Deref); !pointer {
			v.into = []*[]Stmt{&d.Body.List}
		}
	}
	for _, r := range d.Results {
		b.declare(r.Name, d.At).why = "It's a result, so copy it to a variable first"
	}
	b.open()
	b.list(&d.Body.List)
	for _, v := range b.all {
		if v.into != nil && b.mayNeed(v) {
			for _, list := range v.into {
				to := &Ident{At: v.at, Name: v.name}
				*list = append([]Stmt{&Assign{At: v.at, Define: true, Names: []*Ident{to}, Values: []Expr{&Ident{At: v.at, Name: v.name}}}}, *list...)
				b.vars[to] = v
			}
		} else if v.addr.IsValid() && v.why != "" {
			fail(v.addr, "& doesn't work on %s here. %s", v.name, v.why)
		}
	}
	for _, f := range b.later {
		f()
	}
}

// pointerMethod reports whether one of the methods called on v could want a pointer.
func (ck *Checker) pointerMethod(v *boxVar) bool {
	for name := range v.methods {
		if ck.PointerMethods[name] {
			return true
		}
	}
	return false
}

func (b *boxer) mayNeed(v *boxVar) bool {
	if b.global != nil {
		return b.global[v]
	}
	return v != nil && (v.addr.IsValid() || b.ck.pointerMethod(v))
}

func (b *boxer) open() { b.scopes = append(b.scopes, map[string]*boxVar{}) }

func (b *boxer) shut(n int) { b.scopes = b.scopes[:len(b.scopes)-n] }

func (b *boxer) declare(name string, at token.Pos) *boxVar {
	v := &boxVar{name: name, at: at, methods: map[string]bool{}}
	if name != "_" {
		b.scopes[len(b.scopes)-1][name] = v
		b.all = append(b.all, v)
	}
	return v
}

func (b *boxer) find(name string) *boxVar {
	for i := len(b.scopes) - 1; i >= 0; i-- {
		if v := b.scopes[i][name]; v != nil {
			return v
		}
	}
	return nil
}

func (b *boxer) block(k *Block) {
	if k != nil {
		b.open()
		b.list(&k.List)
		b.shut(1)
	}
}

func (b *boxer) list(list *[]Stmt) {
	for i := range *list {
		b.stmt(&(*list)[i], list)
	}
}

// replace puts other statements in the place of old.
func replace(list *[]Stmt, old Stmt, by ...Stmt) {
	i := slices.IndexFunc(*list, func(s Stmt) bool { return s == old })
	*list = slices.Concat((*list)[:i:i], by, (*list)[i+1:])
}

// stmt handles one statement. list is where it is, or nil if it's the start of an if or a
// for.
func (b *boxer) stmt(slot *Stmt, list *[]Stmt) {
	switch s := (*slot).(type) {
	case nil:
	case *Assign:
		b.assign(slot, s, list)
	case *Var:
		b.fields(reflect.ValueOf(&s.Type).Elem())
		b.vars[s.Name] = b.declare(s.Name.Name, s.Name.At)
	case *Block:
		b.block(s)
	case *Breakable:
		b.block(s.Body)
	case *If:
		b.open()
		b.stmt(&s.Init, nil)
		b.expr(&s.Cond)
		b.shadow(func() { b.block(s.Then) }, &s.Then.List)
		b.shadow(func() { b.open(); b.list(&s.Else); b.shut(1) }, &s.Else)
		b.shut(1)
	case *For:
		b.open()
		b.stmt(&s.Init, nil)
		for _, v := range b.scopes[len(b.scopes)-1] {
			v.why = "Each round has a new " + v.name + ", so copy it to a variable first"
		}
		b.fields(reflect.ValueOf(s).Elem().FieldByName("Cond"))
		b.fields(reflect.ValueOf(s).Elem().FieldByName("Invariants"))
		b.fields(reflect.ValueOf(s).Elem().FieldByName("Decreases"))
		b.fields(reflect.ValueOf(s).Elem().FieldByName("Until"))
		b.block(s.Body)
		b.stmt(&s.Post, nil)
		b.shut(1)
	case *Range:
		b.expr(&s.Over)
		b.open()
		for _, id := range []*Ident{s.Key, s.Value} {
			if id != nil {
				b.declare(id.Name, id.At).into = []*[]Stmt{&s.Loop.Body.List}
			}
		}
		b.fields(reflect.ValueOf(s.Loop).Elem().FieldByName("Invariants"))
		b.fields(reflect.ValueOf(s.Loop).Elem().FieldByName("Decreases"))
		b.fields(reflect.ValueOf(s.Loop).Elem().FieldByName("Until"))
		b.block(s.Loop.Body)
		b.shut(1)
	case *Switch:
		b.expr(&s.X)
		for _, k := range s.Cases {
			b.open()
			for _, id := range slices.Concat(k.Names, k.Dims) {
				b.declare(id.Name, id.At).into = []*[]Stmt{&k.Body.List}
			}
			b.block(k.Body)
			b.shut(1)
		}
	case *Select:
		for i := range s.Cases {
			k := &s.Cases[i]
			b.open()
			b.stmt(&k.Do, nil)
			b.shadow(func() { b.block(k.Body) }, &k.Body.List)
			b.shut(1)
		}
	default:
		b.fields(reflect.ValueOf(s).Elem())
	}
}

// shadow runs f, in which each variable of the scope around it is taken for a new one. If
// that needs a box, a copy at the start of list gets it.
func (b *boxer) shadow(f func(), list *[]Stmt) {
	outer := b.scopes[len(b.scopes)-1]
	b.open()
	for name, v := range outer {
		if v.into != nil {
			b.declare(name, v.at).into = []*[]Stmt{list}
		}
	}
	f()
	b.shut(1)
}

func (b *boxer) assign(slot *Stmt, s *Assign, list *[]Stmt) {
	if s.Type != nil {
		b.fields(reflect.ValueOf(&s.Type).Elem())
	}
	for i := range s.Values {
		b.expr(&s.Values[i])
	}
	top := b.scopes[len(b.scopes)-1]
	if len(s.Names) == 1 {
		id := s.Names[0]
		if s.Define {
			b.vars[id] = b.declare(id.Name, id.At)
		} else if v := b.find(id.Name); v != nil {
			v.uses = append(v.uses, func() { s.Box = true })
		}
		return
	}
	if !s.Define {
		vars := make([]*boxVar, len(s.Names))
		for i, id := range s.Names {
			vars[i] = b.find(id.Name)
		}
		b.later = append(b.later, func() {
			if !slices.ContainsFunc(vars, b.mayNeed) {
				return
			}
			first := &Assign{At: s.At, Define: true, Values: s.Values}
			out := []Stmt{first}
			for i, id := range s.Names {
				if id.Name == "_" {
					first.Names = append(first.Names, id)
					continue
				}
				temp := &Ident{At: id.At, Name: "·" + id.Name}
				one := &Assign{At: id.At, Names: []*Ident{id}, Values: []Expr{temp}}
				first.Names, out = append(first.Names, temp), append(out, one)
				if v := vars[i]; v != nil {
					v.uses = append(v.uses, func() { one.Box = true })
				}
			}
			if list == nil {
				*slot = &Block{List: out, End: s.At}
				return
			}
			replace(list, s, out...)
		})
		return
	}
	if s.Define && !slices.ContainsFunc(s.Names, func(id *Ident) bool { return id.Name != "_" && top[id.Name] == nil }) {
		fail(s.At, "there is no new variable on the left, so use = instead") // before temporary ones look new
	}
	// With several names, those with a box need a line of their own.
	for i, id := range s.Names {
		if s.Define && top[id.Name] == nil {
			v := b.declare(id.Name, id.At)
			if v.into = []*[]Stmt{}; list == nil {
				continue // see shadow
			}
			b.later = append(b.later, func() {
				if b.mayNeed(v) {
					to := &Ident{At: id.At, Name: id.Name}
					b.vars[to] = v
					replace(list, s, s, &Assign{At: id.At, Define: true, Names: []*Ident{to}, Values: []Expr{id}})
				}
			})
		} else if v := b.find(id.Name); v != nil && id.Name != "_" {
			b.later = append(b.later, func() {
				if !b.mayNeed(v) {
					return
				}
				if list == nil {
					fail(id.At, "%s has a pointer to it, so give this assignment a line of its own", id.Name)
				}
				temp := &Ident{At: id.At, Name: "·" + id.Name}
				one := &Assign{At: id.At, Names: []*Ident{id}, Values: []Expr{temp}}
				s.Names[i] = temp
				replace(list, s, s, one)
				v.uses = append(v.uses, func() { one.Box = true })
			})
		}
	}
}

// expr handles the expression that slot holds.
func (b *boxer) expr(slot *Expr) {
	switch e := (*slot).(type) {
	case nil, *Known, *Lit, *Num, *Str:
	case *Ident:
		if v := b.find(e.Name); v != nil {
			v.uses = append(v.uses, func() { *slot = &Deref{e.At, e} })
		}
	case *AddressOf:
		if id, ok := e.X.(*Ident); ok {
			if v := b.find(id.Name); v != nil {
				v.whole = true
				if !v.addr.IsValid() {
					v.addr = e.At
				}
				v.uses = append(v.uses, func() { *slot = id })
				return
			}
		}
		if root := b.root(e.X); root != nil && !root.addr.IsValid() {
			root.addr = e.At
		}
		b.expr(&e.X)
	case *Call:
		if f, ok := e.Fn.(*Sel); ok && !e.Bracket {
			b.called = f
			if root := b.root(f); root != nil {
				root.methods[f.Name] = true
			}
		}
		b.fields(reflect.ValueOf(e).Elem())
	case *Sel:
		called := b.called == e
		if id, ok := e.X.(*Ident); ok && !called && b.ck.PointerMethods[e.Name] { // f := x.M keeps &x
			if v := b.find(id.Name); v != nil {
				if v.whole = true; !v.addr.IsValid() {
					v.addr = e.At
				}
				b.expr(&e.X)
			}
		} else if !ok { // x.f means the same if x is a pointer
			b.expr(&e.X)
		}
	case *FuncLit:
		b.open()
		for _, p := range e.Type.Params {
			b.declare(p.Name, e.Type.At).into = []*[]Stmt{&e.Body.List}
		}
		b.block(e.Body)
		b.shut(1)
	case *Routine:
		b.block(e.Body)
	default:
		b.fields(reflect.ValueOf(e).Elem())
	}
}

// root is the variable that x.f.g is a part of, or nil.
func (b *boxer) root(e Expr) *boxVar {
	for {
		switch x := e.(type) {
		case *Sel:
			e = x.X
		case *Ident:
			return b.find(x.Name)
		default:
			return nil
		}
	}
}

var exprType = reflect.TypeFor[Expr]()

// fields goes through all expressions that are directly inside v.
func (b *boxer) fields(v reflect.Value) {
	switch v.Kind() {
	case reflect.Interface:
		if v.IsNil() {
			return
		}
		if v.Type() == exprType {
			b.expr(v.Addr().Interface().(*Expr))
			return
		}
	case reflect.Pointer:
		if e, ok := v.Interface().(*Call); ok && e != nil { // of a go or a defer
			b.called, _ = e.Fn.(*Sel)
		}
		if k, ok := v.Interface().(*Block); ok {
			b.block(k)
		} else if _, ok := v.Interface().(*Ident); !ok && !v.IsNil() && v.Elem().Kind() == reflect.Struct {
			b.fields(v.Elem())
		}
	case reflect.Slice:
		for i := range v.Len() {
			b.fields(v.Index(i))
		}
	case reflect.Struct:
		for i := range v.NumField() {
			b.fields(v.Field(i))
		}
	}
}

// mutexVar turns c := T{...} and var c T into c := &T{...}, if T has a mutex. Such a variable
// can't be a value, because those get copied.
func (c Ctx) mutexVar(id *Ident, typ Expr, value Expr) *Assign {
	v := c.Boxes[id]
	if v == nil || v.mutex || !c.Owner {
		return nil
	}
	lit, ok := value.(*StructLit)
	if value != nil && (!ok || typ != nil) {
		return nil
	}
	if value == nil {
		lit = &StructLit{Type: typ, End: typ.Pos()}
	}
	var ty Value
	if try(func() { t, _ := c.infer(lit.Type); ty = eval(c.Env, t) }) != nil || !hasMutex(ty) {
		return nil
	}
	v.mutex, v.done = true, true
	for _, use := range v.uses {
		use()
	}
	delete(c.Assigned, id.Name)
	c.note(c.Body.List, nil)
	return &Assign{At: id.At, Define: true, Names: []*Ident{id}, Values: []Expr{&AddressOf{At: id.At, X: lit}}}
}

// boxed is called after the declaration of id, with c.Locals ending in that variable. It
// gives it a box if it needs one.
func (c Ctx) boxed(id *Ident, next func(Ctx) Term) Term {
	v := c.Boxes[id]
	i := c.lookup(id.Name)
	if v == nil || v.mutex || i < 0 || !c.Owner {
		return next(c)
	}
	l := c.Locals[i]
	if !v.done && !v.addr.IsValid() && !hasMutex(l.Type) {
		need := false
		for name := range v.methods {
			g := c.Globals[typeName(l.Type)+"."+name]
			if g != nil && g.Decl != nil && g.Decl.Method && len(g.Decl.Params) > 0 {
				_, ptr := g.Decl.Params[0].Type.(*Deref)
				need = need || ptr && !isPointer(l.Type)
			}
		}
		if !need {
			return next(c)
		}
	}
	if isGroup(l.Type) || isPointer(l.Type) && !v.whole {
		return next(c)
	}
	if lends(l.Type) && c.Grows["*"] && !l.New {
		if z := c.zero(l.Type); z == nil || !equal(c.level(), z, c.Env[i]) {
			fail(l.At, "something here writes to a slice or a map through a pointer to it, and a pointer goes to %s. So it needs a slice or map of its own to start with", id.Name)
		}
	}
	if !v.done {
		v.done = true
		for _, use := range v.uses {
			use()
		}
		delete(c.Assigned, id.Name)
		c.note(c.Body.List, nil)
	}
	return c.place(id.At, c.Env[i], l.Type, func(Value) {}, func(c Ctx, t Term, ty Value) Term {
		p := eval(c.Env, t)
		c.Locals = append([]Local(nil), c.Locals...)
		for k := range c.Locals {
			if c.Locals[k].ID == l.ID {
				c.Locals[k].Hidden = true
			}
		}
		if x, ok := p.(VVar); ok {
			c.Locals[x.Level].Name = id.Name
		}
		return next(c.add(Local{Name: id.Name, Type: ty, ID: c.level(), At: id.At}, p))
	})
}
