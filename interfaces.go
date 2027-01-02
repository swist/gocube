package main

// interfaces.go: interface types, and what is in them.
//
//	pure type Reader interface {
//		Read(p []byte) (n int, err error)
//			preserves owns(self) && owns(p)
//			ensures 0 <= n && n <= len(p)
//	}
//
// A method of an interface is a func that is only trusted: a call goes by the contract,
// because nobody knows which method runs. Where a *File becomes a Reader, the checker makes
// sure that File.Read keeps that contract. For that it checks a func that nobody has to
// write, see fulfils:
//
//	checked func Read(f *File, p []byte) (n int, err error)
//		[the contract of Reader.Read, with f for self]
//	{
//		return f.Read(p)
//	}
//
// For the theory, a value in an interface is boxed(type, value), whatever the interface.
//
// Who may use a pointer that is in an interface? There are two kinds of interfaces:
//
//   - One with a method that says something about the memory of self, such as Reader. There
//     owns(r) is the right to use it, as for a pointer.
//   - All others, such as error. Everybody may copy such a value and call its methods at any
//     time. So whatever is in there is never written to again, or it has a mutex. Putting a
//     pointer in one gives it away for good. I call these free.

import (
	"cmp"
	"go/token"
	"maps"
	"slices"
	"strings"
)

// Iface is a declared interface.
type Iface struct {
	Name    string
	Methods []string // declared here
	Embeds  []Expr
	decls   []*Decl // of the methods
	Open    bool    // it has more methods, which nobody wrote down
	free    *bool
}

const ifacePrefix = "interface:"

// anyName is how the parser writes any where it's the type of a value, and not a type of types.
const anyName = "interface{}"

var (
	vAny   = VPrim{Op: ifacePrefix + "any"}
	inside = VPrim{Op: "what is in it"} // the type of what an interface with an owner points to
)

// ifaceName gives the name of an interface type, or "".
func ifaceName(ty Value) string {
	p, ok := ty.(VPrim)
	if !ok {
		return ""
	}
	if p.Op == "error" {
		return "error"
	}
	name, _ := strings.CutPrefix(p.Op, ifacePrefix)
	if name == p.Op {
		return ""
	}
	return name
}

func isIface(ty Value) bool { return ifaceName(ty) != "" }

// ---- Parsing

// isInterface looks for type Name interface {, or type pkg.Name interface {.
func (p *parser) isInterface() bool {
	i := p.i
	if p.toks[i].kind != token.TYPE || p.toks[i+1].kind != token.IDENT {
		return false
	}
	if i += 2; p.toks[i].kind == token.PERIOD {
		i += 2
	}
	if p.isTemplate(i) {
		for i++; p.toks[i].kind != token.RBRACK; i++ {
			if p.toks[i].kind == token.EOF {
				return false
			}
		}
		i++
	}
	return p.toks[i].kind == token.INTERFACE && p.toks[i+1].kind == token.LBRACE
}

// interfaceDecl parses an interface. Its methods become trusted funcs.
func (p *parser) interfaceDecl(d *Decl) []*Decl {
	defer p.anyIsValue(true)()
	p.want(token.TYPE)
	d.NameTok = p.i
	d.Name = p.qualifiedName()
	d.Last = p.i
	d.Kind, d.Sort, d.Iface = "trusted", "type", &Iface{Name: d.Name}
	d.Open, d.Close = p.i, p.i
	if p.isTemplate(p.i) {
		if d.Kind = "trusted"; !strings.Contains(d.Name, ".") {
			fail(p.peek().pos, "an interface with parameters of its own only works for a trusted one, from another package")
		}
		p.next()
		p.anyIsValue(false)
		d.TParams = p.params(token.RBRACK)
		p.anyIsValue(true)
		d.Template = true
	}
	p.want(token.INTERFACE)
	p.want(token.LBRACE)
	out := []*Decl{d}
	for p.peek().kind != token.RBRACE {
		first := p.i
		if t := p.peek(); t.kind == token.ELLIPSIS {
			if !strings.Contains(d.Name, ".") {
				fail(t.pos, "... says that there are more methods, which only makes sense for an interface from another package")
			}
			p.next()
			d.Iface.Open = true
			p.got(token.SEMICOLON)
			break
		}
		m := &Decl{Kind: "trusted", Sort: "func", Method: true, At: p.peek().pos, First: p.i}
		if t := p.peek(); t.kind == token.IDENT && t.lit == "pure" && p.toks[p.i+1].kind == token.IDENT {
			p.next()
			m.Pure = true
			p.erase = append(p.erase, span{from: p.file.Offset(t.pos), to: p.file.Offset(t.pos) + len(t.lit)})
		}
		if p.peek().kind != token.IDENT || p.toks[p.i+1].kind != token.LPAREN {
			if k := p.peek().kind; k != token.IDENT || m.Pure {
				fail(p.peek().pos, "an interface can only have methods and other interfaces here")
			}
			d.Iface.Embeds = append(d.Iface.Embeds, p.typ())
			if !p.got(token.SEMICOLON) {
				break
			}
			continue
		}
		m.NameTok = p.i
		name := p.want(token.IDENT)
		if slices.Contains(d.Iface.Methods, name.lit) {
			fail(name.pos, "%s is there twice", name.lit)
		}
		d.Iface.Methods = append(d.Iface.Methods, name.lit)
		m.Name = d.Name + "." + name.lit
		m.Open, m.Close = p.i, p.i
		p.want(token.LPAREN)
		self := Param{Name: "self", Type: &Known{name.pos, VPrim{Op: ifacePrefix + d.Name}, VUniv{Level: 0}}, Text: d.Name}
		m.Params = append([]Param{self}, p.params(token.RPAREN)...)
		m.variadic()
		if k := p.peek().kind; k != token.SEMICOLON && k != token.RBRACE {
			p.results(m)
		}
		if m.Pure {
			if len(m.Results) != 1 {
				fail(name.pos, "a pure func needs one result")
			}
			m.Result = m.Results[0].Type
		}
		c := p.interfaceContract()
		notNil := &Binary{name.pos, token.NEQ, &Ident{At: name.pos, Name: "self"}, &Ident{At: name.pos, Name: "nil"}}
		m.Requires, m.Ensures = append([]Expr{notNil}, c["requires"]...), c["ensures"]
		m.Last = p.i
		if m.Last == first {
			break
		}
		out, d.Iface.decls = append(out, m), append(d.Iface.decls, m)
		if !p.got(token.SEMICOLON) {
			break
		}
	}
	p.want(token.RBRACE)
	d.Stop = p.i
	p.endDecl()
	return out
}

// checkInterface replaces the declaration of pkg.Name, which starts at offset from, by Go that
// compares it with the real one.
func (p *parser) checkInterface(from, first int, open bool) {
	text, to := "", p.lastEnd()
	own, tparams := "", ""
	begin := first + 4 // after type pkg.Name
	if p.isTemplate(begin) {
		var names []string
		for ; p.toks[begin].kind != token.INTERFACE; begin++ {
			t := p.toks[begin]
			if k := p.toks[begin-1].kind; k == token.LBRACK || k == token.COMMA {
				names = append(names, t.lit)
			}
			tparams += cmp.Or(t.lit, t.kind.String()) + " "
		}
		own = "[" + strings.Join(names, ", ") + "]"
	}
	for _, t := range p.toks[begin:p.i] {
		at := p.file.Offset(t.pos)
		if at >= to || slices.ContainsFunc(p.erase, func(s span) bool { return s.from <= at && at < s.to }) {
			continue
		}
		if t.kind == token.ELLIPSIS && open && at >= p.file.Offset(p.toks[p.i-3].pos) {
			continue
		}
		if t.kind == token.SEMICOLON {
			text += "; "
		} else if t.lit != "" {
			text += t.lit + " "
		} else {
			text += t.kind.String() + " "
		}
	}
	text = strings.TrimSuffix(text, "; ")
	p.erase = append(p.erase, span{from, to, "func _" + tparams + "(a " + p.toks[first+1].lit + "." + p.toks[first+3].lit + own + ", b " + text + ") { b = a" + map[bool]string{false: "; a = b"}[open] + " } "})
}

// interfaceContract is contract, for a method without a body.
func (p *parser) interfaceContract() map[string][]Expr {
	from, at := p.lastEnd(), p.i
	c := p.contract("requires", "ensures", "preserves")
	if p.i > at {
		p.erase = append(p.erase, span{from: from, to: p.lastEnd()})
	}
	return c
}

// anyIsValue sets what any means: an interface, or the type of all types. It returns a func
// that puts it back.
func (p *parser) anyIsValue(is bool) func() {
	old := p.anyValue
	p.anyValue = is
	return func() { p.anyValue = old }
}

// typeSwitch parses switch v := x.(type) { ... }, or returns nil if it's another switch.
func (p *parser) typeSwitch() Stmt {
	i, parens := p.i+1, 0
	for ; p.toks[i].kind != token.LBRACE || parens > 0; i++ {
		switch p.toks[i].kind {
		case token.LPAREN:
			if parens++; p.toks[i-1].kind == token.PERIOD && p.toks[i+1].kind == token.TYPE && p.toks[i+3].kind == token.LBRACE {
				parens = -1
			}
		case token.RPAREN:
			parens--
		case token.EOF:
			return nil
		}
		if parens < 0 {
			break
		}
	}
	if parens >= 0 {
		return nil
	}
	at := p.next().pos
	back := p.inside(true)
	var before []Stmt
	name := &Ident{At: at, Name: "_"}
	take := func() bool { // v := x.(type)
		if p.toks[p.i].kind == token.IDENT && p.toks[p.i+1].kind == token.DEFINE {
			start, erased := p.i, len(p.erase)
			t := p.next()
			p.next()
			if a, ok := p.expr().(*TypeAssert); ok && a.Type == nil {
				name = &Ident{At: t.pos, Name: t.lit}
				before = append(before, &Assign{At: at, Define: true, Names: []*Ident{{At: at, Name: "·tag"}}, Values: []Expr{a.X}})
				return true
			}
			p.i, p.erase = start, p.erase[:erased]
		} else if !p.assigns() {
			if a, ok := p.expr().(*TypeAssert); ok && a.Type == nil {
				before = append(before, &Assign{At: at, Define: true, Names: []*Ident{{At: at, Name: "·tag"}}, Values: []Expr{a.X}})
				return true
			}
		}
		return false
	}
	if !take() {
		before = append(before, prefix(p.simple())...)
		p.want(token.SEMICOLON)
		if !take() {
			fail(at, "this switch isn't supported here")
		}
	}
	back()
	p.want(token.LBRACE)
	tag := func() Expr { return &Ident{At: at, Name: "·tag"} }
	type branch struct {
		types []Expr // nil for default
		at    token.Pos
		body  []Stmt
	}
	var all []branch
	for p.peek().kind != token.RBRACE {
		k := branch{at: p.peek().pos}
		if t := p.next(); t.kind == token.CASE {
			for {
				k.types = append(k.types, p.typ())
				if !p.got(token.COMMA) {
					break
				}
			}
		} else if t.kind != token.DEFAULT {
			fail(t.pos, "expected case or default")
		} else if slices.ContainsFunc(all, func(b branch) bool { return b.types == nil }) {
			fail(t.pos, "there is a default already")
		}
		p.want(token.COLON)
		for t := p.peek(); t.kind != token.CASE && t.kind != token.DEFAULT && t.kind != token.RBRACE; t = p.peek() {
			k.body = flat(k.body, p.stmt())
			if !p.got(token.SEMICOLON) {
				break
			}
		}
		all = append(all, k)
	}
	end := p.next().pos
	bind := func(k branch, x Expr) []Stmt { // v is there in the body only
		if name.Name == "_" {
			return k.body
		}
		v := &Assign{At: name.At, Define: true, Names: []*Ident{{At: name.At, Name: name.Name}}, Values: []Expr{x}}
		return append([]Stmt{v}, k.body...)
	}
	var rest []Stmt
	breaks := false
	for _, k := range all {
		breaks = breaks || leavesSwitch(k.body)
		if k.types == nil {
			rest = []Stmt{&Block{List: bind(k, tag()), End: end}}
		}
	}
	for i := len(all) - 1; i >= 0; i-- {
		k := all[i]
		if k.types == nil {
			continue
		}
		isNil := func(t Expr) bool { id, ok := t.(*Ident); return ok && id.Name == "nil" }
		var cond Expr
		var tests []Stmt
		for j, t := range k.types {
			var one Expr = &Binary{t.Pos(), token.EQL, tag(), &Ident{At: t.Pos(), Name: "nil"}}
			if !isNil(t) {
				got, ok := &Ident{At: t.Pos(), Name: "_"}, &Ident{At: t.Pos(), Name: "·is" + strings.Repeat("'", j)}
				if len(k.types) == 1 && name.Name != "_" {
					got.Name = "·got"
				}
				tests = append(tests, &Assign{At: t.Pos(), Define: true, Names: []*Ident{got, ok}, Values: []Expr{&TypeAssert{X: tag(), At: t.Pos(), Type: t}}})
				one = &Ident{At: t.Pos(), Name: ok.Name}
			}
			if cond == nil {
				cond = one
			} else {
				cond = &Binary{t.Pos(), token.LOR, cond, one}
			}
		}
		x := tag()
		if len(k.types) == 1 && !isNil(k.types[0]) {
			x = &Ident{At: k.at, Name: "·got"}
		}
		rest = []Stmt{&Block{List: append(tests, &If{At: k.at, Cond: cond, Then: &Block{List: bind(k, x), End: end}, Else: rest}), End: end}}
	}
	b := &Block{List: append(before, rest...), End: end}
	if breaks {
		return &Breakable{Body: b}
	}
	return b
}

// ---- Methods

// ownMethod finds a method that ty has, also one of an interface that is embedded in it.
func (ck *Checker) ownMethod(ty Value, name string) *Global {
	if g := ck.Globals[typeName(ty)+"."+name]; g != nil && g.Decl != nil && g.Decl.Method {
		return g
	}
	if i := ck.Ifaces[ifaceName(ty)]; i != nil {
		for _, e := range ck.embedded(i) {
			if g := ck.ownMethod(e, name); g != nil {
				return g
			}
		}
	}
	return nil
}

func (ck *Checker) embedded(i *Iface) (out []Value) {
	c := ck.newCtx(&Decl{})
	for _, e := range i.Embeds {
		t, _ := c.typ(e)
		ty := eval(nil, t)
		if !isIface(ty) {
			fail(e.Pos(), "only another interface can be embedded in one here")
		}
		out = append(out, ty)
	}
	return out
}

// embeds gives the names of the interfaces that are embedded in one.
func (i *Iface) embeds() (out []string) {
	if i == nil {
		return nil
	}
	for _, e := range i.Embeds {
		visit(e, func(n any) {
			switch n := n.(type) {
			case *Sel:
				if pkg, ok := n.X.(*Ident); ok {
					out = append(out, pkg.Name+"."+n.Name)
				}
			case *Ident:
				out = append(out, n.Name)
			}
		})
	}
	return out
}

// methodsOf lists the methods of an interface.
func (ck *Checker) methodsOf(name string) (out []*Global) {
	if name == "error" {
		return []*Global{errorMethod}
	}
	i := ck.Ifaces[name]
	if i == nil {
		return nil
	}
	for _, m := range i.Methods {
		out = append(out, ck.Globals[name+"."+m])
	}
	for _, e := range ck.embedded(i) {
		for _, g := range ck.methodsOf(ifaceName(e)) {
			if !slices.ContainsFunc(out, func(o *Global) bool { return shortName(o.Decl.Name) == shortName(g.Decl.Name) }) {
				out = append(out, g)
			}
		}
	}
	return out
}

// isFree reports whether nobody owns what is in an interface, see above.
func (ck *Checker) isFree(name string) bool {
	i := ck.Ifaces[name]
	if i == nil {
		return true // any, and error
	}
	if i.free == nil {
		free := !slices.ContainsFunc(i.decls, func(d *Decl) bool { return claimsOf(d.Requires, "self") })
		for _, e := range ck.embedded(i) {
			free = free && ck.isFree(ifaceName(e))
		}
		i.free = &free
	}
	return *i.free
}

// claimsOf reports whether a contract says who may use the memory of x.
func claimsOf(es []Expr, x string) (found bool) {
	for _, e := range es {
		visit(e, func(n any) {
			if call, ok := n.(*Call); ok && len(call.Args) == 1 {
				f, _ := call.Fn.(*Ident)
				id, _ := call.Args[0].(*Ident)
				if f != nil && id != nil && id.Name == x {
					found = found || f.Name == "owns" || f.Name == "reads" || f.Name == "shared" || f.Name == "frozen"
				}
			}
		})
	}
	return found
}

// ---- Putting something in an interface

// given is something that went into a free interface, see settle.
type given struct {
	at   token.Pos
	ptr  Value
	elem Value // what it points to, or inside
	name string

	where string // if it's not an interface
	fixed bool   // it was frozen before, and is only read here
}

// fitTo is fits, but where an interface is needed, it puts the value in one.
func (c Ctx) fitTo(e Expr, t Term, got, want Value) Term {
	if isFixed(got) || isFixed(want) {
		got, want = c.fixedTo(e, eval(c.Env, t), got, want)
	}
	if isIface(want) && !isIface(got) {
		return c.toIface(e, t, got, want)
	}
	if isIface(want) {
		c.fulfils(e.Pos(), got, want)
		if v := eval(c.Env, t); !c.Lending && c.isFree(ifaceName(want)) && !c.Spec && c.Owner {
			if slices.ContainsFunc(c.Unfree, func(x Value) bool { return equal(c.level(), x, v) }) || !c.isFree(ifaceName(got)) {
				c.givesAway(given{at: e.Pos(), ptr: v, elem: inside, name: ifaceName(want)})
			}
		}
		return t
	}
	c.fits(e, got, want)
	if u, ok := want.(VUniv); ok {
		c.fulfilsBound(e.Pos(), eval(c.Env, t), u.Bound)
	}
	return t
}

func (c Ctx) toIface(e Expr, t Term, got, want Value) Term {
	name := ifaceName(want)
	if isFunc(got) {
		fail(e.Pos(), "a func can't be put in an interface for now")
	}
	if _, ok := got.(VUniv); ok {
		fail(e.Pos(), "this is a type, and a value is needed here")
	}
	tag, ok := c.tag(got)
	if !ok {
		fail(e.Pos(), "%s can't be put in an interface here, because its type isn't known while checking", c.show(got))
	}
	c.fulfils(e.Pos(), got, want)
	ck := c.Checker
	if !slices.ContainsFunc(ck.InIfaces, func(x Value) bool { return sameType(ck, x, got) }) {
		ck.InIfaces = append(ck.InIfaces, got)
	}
	v := eval(c.Env, t)
	if isPointer(got) && !c.Spec {
		if !c.Owner {
			fail(e.Pos(), "only a checked func can put a pointer in an interface, because then nobody may write to that memory any more")
		}
		if !c.toleratesNil(got) {
			c.mustProve(e.Pos(), "that this pointer isn't nil. In an interface, it wouldn't be equal to nil any more, which is a common mistake", negate(prim("same", v, null(got))))
		}
		if c.isFree(name) && !c.Lending {
			c.givesAway(given{at: e.Pos(), ptr: v, elem: got.(VPrim).Args[0], name: name})
		}
	} else if d, ok := got.(VData); ok && len(d.D.Guards) > 0 && !c.Spec {
		fail(e.Pos(), "%s says something about memory in its requires, so only a pointer to one can be put in an interface for now", d.D.Name)
	}
	return TPrim{Op: "boxed", Args: []Term{TLit{tag}, t}}
}

func (c Ctx) givesAway(g given) {
	if c.Gave == nil {
		fail(g.at, "a pointer can't be put in an interface here. Do that on a line of its own first")
	}
	*c.Gave = append(*c.Gave, g)
}

// tag is what a type is called in an interface. Two types have the same one only if they are
// the same for Go.
func (c Ctx) tag(ty Value) (string, bool) {
	if len(c.Locals) > 0 {
		for _, l := range c.Locals {
			if _, isType := l.Type.(VUniv); isType && !l.Hidden {
				if _, ok := (Ctx{Checker: c.Checker}).typeText(ty); !ok {
					return "", false
				}
			}
		}
	}
	s, ok := (Ctx{Checker: c.Checker}).typeText(ty)
	return s, ok && s != ""
}

func sameType(ck *Checker, a, b Value) bool {
	c := Ctx{Checker: ck}
	x, _ := c.typeText(a)
	y, _ := c.typeText(b)
	return x == y
}

// settled does what putting a pointer in a free interface takes: from now on, nobody may write
// to what it points to.
func (c Ctx) settleGiven() Ctx {
	if c.Gave == nil {
		return c
	}
	list := *c.Gave
	c.Gave = c.newList() // each branch has its own from here
	for _, g := range list {
		if g.fixed {
			c = c.holdFixed(g.ptr, g.elem)
			continue
		}
		c = c.freeze(g.at, g.ptr, g.elem, cmp.Or(g.where, "an interface ("+g.name+") that everybody may use"))
	}
	return c
}

func (c Ctx) freeze(at token.Pos, ptr, elem Value, where string) Ctx {
	if c.proves(prim("same", ptr, prim("nil", elem))) || c.proves(VLit{false}) {
		return c
	}
	if c.forEverybody(elem) {
		return c
	}
	if hasMutex(elem) {
		if _, ok := c.isShared(ptr); !ok {
			fail(at, "%s goes into %s, so it has to be shared: requires shared(%s)", c.show(ptr), where, c.show(ptr))
		}
		return c
	}
	c = c.uncover(ptr)
	i := c.find(ptr)
	what := "that " + c.show(ptr) + " may go into " + where
	if i < 0 {
		c.whichOne(ptr, elem, try(func() { c.notHeld(at, ptr, what) }))
	}
	c.isThere(at, c.Held[i], what)
	m := c.Held[i]
	if m.Frozen {
		return c
	}
	if m.Read {
		fail(at, "can't prove %s\n    this func may only read %s, and has to give it back. Then somebody could write to it", what, c.show(ptr))
	}
	if d, ok := m.Type.(VData); ok { // all that belongs to it goes along
		for _, k := range c.partsOf(d, m.Val) {
			if k.elem == nil || isOpen(k.elem) || isComing(k.elem) || isDuty(k.elem) || isFunc(k.elem) || k.kind == "shared" && !hasMutex(k.elem) {
				fail(at, "can't prove %s\n    %s has a requires about memory that belongs to it, and that can't go along yet", what, c.show(m.Type))
			}
			in := c
			if k.unless != nil {
				if c.proves(k.unless) {
					continue
				}
				in = in.assume(k.unless, false)
			}
			c.Held = in.freeze(at, k.ptr, k.elem, where).Held
		}
		i = c.find(ptr)
	}
	c.used(m, true)
	c.Held = append([]cell(nil), c.Held...)
	if equal(c.level(), m.Type, inside) { // whatever it is, it's gone
		c.Held = append(c.Held[:i], c.Held[i+1:]...)
		return c
	}
	c.Held[i].Read, c.Held[i].Frozen, c.Held[i].FrozenAt = true, true, at
	c.Held[i].InField = strings.HasPrefix(where, "a field")
	if m.Unless == nil { // what a contract says about it later is about frozenValue
		try(func() {
			is := c.fieldwise(m.Type, c.quote(frozenValue(ptr)), c.quote(m.Val))
			if is != nil {
				c = c.assume(eval(c.Env, is), true)
			}
		})
	}
	return c
}

// partsOf lists what the struct v says about memory in its requires. For something that isn't
// about one pointer, elem is nil.
func (c Ctx) partsOf(d VData, v Value) (out []claim) {
	if len(d.D.Guards) == 0 {
		return nil
	}
	f := c.fieldsOf(d, v)
	f.Spec = true
	for _, e := range conjuncts(d.D.Guards) {
		if k := f.claim(e); k.kind != "" {
			out = append(out, k)
		}
	}
	return out
}

// uncover makes p one of the things that are held, if it's in something frozen that has it: if
// p is frozen and p.Next belongs to it, then that is frozen as well.
func (c Ctx) uncover(p Value) Ctx {
	field, ok := p.(VElim)
	if !ok || !c.Owner || !field.D.Struct {
		return c
	}
	for ok {
		p, below := field.X, false
		if field, below = p.(VElim); !below {
			if f, isIn := p.(VPrim); isIn && f.Op == "frozen" {
				c = c.uncover(f.Args[0])
			}
			break
		}
	}
	if slices.ContainsFunc(c.Held, func(m cell) bool { return equal(c.level(), m.Ptr, p) }) {
		return c
	}
	for _, m := range c.Held {
		d, ok := m.Type.(VData)
		if !ok || !m.Frozen {
			continue
		}
		for _, k := range c.partsOf(d, m.Val) {
			if k.elem != nil && k.kind != "shared" && equal(c.level(), k.ptr, p) {
				unless := either(m.Unless, k.unless)
				c = c.assume(either(unless, negate(prim("same", p, k.null))), true)
				return c.hold(cell{Ptr: p, Val: frozenValue(p), Type: k.elem, Read: true, Frozen: true, FrozenAt: m.FrozenAt, Unless: unless})
			}
		}
	}
	return c
}

// foundError adds what errors.As(err, target) does that its contract can't say. args are the
// type of *target, err and target.
func (c Ctx) foundError(at token.Pos, args []Value, ok Value) Ctx {
	ty := args[0]
	if isIface(ty) {
		c.asks(at, ty)
		return c
	}
	if g := c.ownMethod(ty, "Error"); g == nil {
		fail(at, "errors.As panics here, because %s has no method Error", c.show(ty))
	} else if _, ptr := g.Decl.Params[0].Type.(*Deref); ptr && !isPointer(ty) {
		fail(at, "errors.As panics here, because only a *%s has the method Error, so target has to point to one of those", c.show(ty))
	}
	if i := c.find(args[2]); i >= 0 && isPointer(ty) {
		return c.foundIn(c.Held[i].Val, ty.(VPrim).Args[0], negate(ok))
	}
	return c
}

// asks notes that some interface may have to be a w too, see crossChecks.
func (c Ctx) asks(at token.Pos, w Value) {
	name := ifaceName(w)
	if !slices.ContainsFunc(c.AskedFor, func(o Value) bool { return ifaceName(o) == name }) {
		c.Checker.AskedFor = append(c.Checker.AskedFor, w)
		if c.AskedAt == nil {
			c.Checker.AskedAt = map[string]token.Pos{}
		}
		c.AskedAt[name] = at
	}
}

// whyFrozen says since when m can't be written to.
func (c Ctx) whyFrozen(m cell) string {
	if m.InField {
		return "it's in a field that says frozen(...)" + c.sinceLine(m.FrozenAt) + ", and whoever has a copy of that may look at it at any time. Give the field a new pointer instead"
	}
	if m.FrozenAt.IsValid() {
		return "it was put in an interface" + c.onLine(m.FrozenAt) + ", and whoever has that may look at it at any time"
	}
	return "it's frozen, so others may look at it at any time"
}

// claimIface handles owns(r) and the like, where r is an interface.
func (c Ctx) claimIface(id *Ident, x Expr, v, ty Value) claim {
	if id.Name != "owns" && id.Name != "reads" && id.Name != "frozen" {
		fail(id.At, "%s doesn't work for an interface. Say owns, reads or frozen, or nothing if everybody may use it", id.Name)
	}
	if b, ok := v.(VPrim); ok && b.Op == "boxed" { // it's known what is in it
		for _, t := range c.InIfaces {
			if s, _ := (Ctx{Checker: c.Checker}).typeText(t); s != b.Args[0].(VLit).V {
				continue
			}
			if !isPointer(t) || c.forEverybody(t.(VPrim).Args[0]) {
				return claim{kind: "slice"} // a copy, which needs no right
			}
			return claim{kind: id.Name, x: x, ptr: b.Args[1], elem: t.(VPrim).Args[0], null: null(t)}
		}
	}
	return claim{kind: id.Name, x: x, ptr: v, elem: inside, null: null(ty)}
}

// forEverybody reports whether a trusted type sees to it itself that several goroutines can use
// it, such as os.File. Then its methods say nothing about who has it.
func (ck *Checker) forEverybody(ty Value) bool {
	if p, ok := ty.(VPrim); !ok || !strings.HasPrefix(p.Op, opaque) {
		return false
	}
	if ck.ForAll[typeName(ty)] {
		return true
	}
	some := false
	for _, g := range ck.Globals {
		if g.Decl != nil && g.Decl.Method && strings.HasPrefix(g.Decl.Name, typeName(ty)+".") && len(g.Decl.Params) > 0 {
			if _, ptr := g.Decl.Params[0].Type.(*Deref); !ptr || claimsOf(g.Decl.Requires, g.Decl.Params[0].Name) {
				return false
			}
			some = true
		}
	}
	return some
}

// putBack undoes what v.(T) does to memory: what that found belongs to v again.
func (c Ctx) putBack(v Value) []cell {
	at := slices.IndexFunc(c.Held, func(m cell) bool {
		return equal(c.level(), m.Type, inside) && equal(c.level(), m.Ptr, v)
	})
	if at < 0 || c.Held[at].Unless == nil {
		return c.Held
	}
	out := append([]cell(nil), c.Held...)
	for i, m := range out {
		p, ok := m.Ptr.(VPrim)
		if !ok || p.Op != "unboxed" || !equal(c.level(), p.Args[1], v) || m.Lent || len(m.Readers) > 0 || m.Frozen {
			continue
		}
		c.used(m, !m.Read)
		out[i].ID = 0
		if m.Unless == nil {
			out[at].Unless = nil
		} else if out[at].Unless != nil {
			u, w := out[at].Unless, m.Unless
			if out[at].Unless = negate(either(negate(u), negate(w))); c.proves(negate(out[at].Unless)) {
				out[at].Unless = nil
			}
		}
	}
	return slices.DeleteFunc(out, func(m cell) bool { return m.ID == 0 })
}

// comparesIfaces notes a comparison of two interfaces, for mixed.
func (c Ctx) comparesIfaces(at token.Pos, ty Value) {
	name := ifaceName(ty)
	if c.Compares == nil {
		c.Checker.Compares = map[string]token.Pos{}
	}
	if _, ok := c.Compares[name]; !ok {
		c.Compares[name] = at
	}
}

// showsIface handles an argument for ...any that is an interface. fmt may print all that is
// behind it.
func (c Ctx) showsIface(a argument, id *Ident, v, ty Value) {
	if !c.Printed.IsValid() {
		c.Checker.Printed = a.Pos()
	}
	mine := !c.isFree(ifaceName(ty)) || slices.ContainsFunc(c.Unfree, func(u Value) bool { return equal(c.level(), u, v) })
	if b, ok := v.(VPrim); ok && b.Op == "boxed" || !mine || c.proves(prim("same", v, null(ty))) {
		return
	}
	c.Held = c.putBack(v)
	i := c.find(v)
	if i < 0 {
		fail(a.Pos(), "%s could look at what is in %s, but this func can't prove that it may read that: reads(%s)", id.Name, c.show(v), c.show(v))
	}
	c.isThere(a.Pos(), c.Held[i], "that "+id.Name+" may look at what is in "+c.show(v))
	c.used(c.Held[i], false)
}

// comparesInside: if what is in an interface has an interface in it, then a comparison of the first also compares the second.
func (c Ctx) comparesInside() {
	for more := true; more; {
		before := len(c.Compares)
		for name, at := range maps.Clone(c.Compares) {
			for _, t := range c.InIfaces {
				if !c.neverIn(t, name) {
					c.ifacesIn(t, at)
				}
			}
		}
		more = len(c.Compares) > before
	}
}

func (c Ctx) ifacesIn(ty Value, at token.Pos) {
	switch t := ty.(type) {
	case VPrim:
		if t.Op == "array" {
			c.ifacesIn(t.Args[1], at)
		} else if isIface(ty) {
			c.comparesIfaces(at, ty)
		}
	case VData:
		if t.D.Struct && !t.D.Partial {
			for _, f := range t.D.Cons[0].Fields {
				c.ifacesIn(eval(t.Args, f), at)
			}
		}
	}
}

// comparable reports whether two values of a type may be compared in an interface. Go panics
// if they have a slice in them, for example. And a float isn't always equal to itself.
func (ck *Checker) comparable(ty Value) bool {
	switch ty := ty.(type) {
	case VPrim:
		if ty.Op == "array" {
			return ck.comparable(ty.Args[1])
		}
		return !isFloat(ty) && !lends(ty)
	case VData:
		if !ty.D.Struct || ty.D.Partial {
			return !ty.D.Struct
		}
		for _, f := range ty.D.Cons[0].Fields {
			if !ck.comparable(eval(ty.Args, f)) {
				return false
			}
		}
		return true
	}
	return !isFunc(ty)
}

// frozenValue is what p points to, if nobody ever writes to that again.
func frozenValue(p Value) Value { return prim("frozen", p, VLit{true}) }

// foundIn gives what is known of a pointer that was in a free interface, if unless is false.
func (c Ctx) foundIn(p, elem, unless Value) Ctx {
	if c.toleratesNil(prim("*", elem)) {
		unless = either(unless, prim("same", p, prim("nil", elem)))
	}
	c = c.assume(either(unless, negate(prim("same", p, prim("nil", elem)))), true)
	if hasMutex(elem) {
		return c.share(p, elem, unless)
	}
	for _, m := range c.Held {
		if equal(c.level(), m.Ptr, p) {
			return c
		}
	}
	if r := inRange(elem, frozenValue(p)); r != nil {
		c = c.assume(either(unless, r), true)
	}
	return c.hold(cell{Ptr: p, Val: frozenValue(p), Type: elem, Read: true, Frozen: true, Unless: unless})
}

// toleratesNil reports whether all methods with a pointer to ty as their receiver say that it
// can be nil: requires p == nil || reads(p). Then a nil pointer may be in an interface.
func (ck *Checker) toleratesNil(ty Value) bool {
	some := false
	for _, g := range ck.Globals {
		if g.Decl == nil || !g.Decl.Method || g.Decl.Iface != nil || !strings.HasPrefix(g.Decl.Name, typeName(ty)+".") {
			continue
		}
		if _, ptr := g.Decl.Params[0].Type.(*Deref); !ptr {
			return false // calling it goes through the pointer
		}
		some = true
		x := g.Decl.Params[0].Name
		for _, e := range conjuncts(g.Decl.Requires) {
			if b, ok := e.(*Binary); ok && b.Op == token.LOR {
				if eq, ok := b.L.(*Binary); ok && eq.Op == token.EQL && isIdent(eq.L, x) && isIdent(eq.R, "nil") {
					continue
				}
			}
			if claimsOf([]Expr{e}, x) || mentionsIdent(e, x) {
				return false
			}
		}
	}
	return some
}

func isIdent(e Expr, name string) bool {
	id, ok := e.(*Ident)
	return ok && id.Name == name
}

func mentionsIdent(e Expr, name string) (found bool) {
	visit(e, func(n any) {
		if id, ok := n.(*Ident); ok && id.Name == name {
			found = true
		}
	})
	return found
}

// fulfils makes sure that the methods of a type keep the contracts of an interface.
func (c Ctx) fulfils(at token.Pos, got, want Value) {
	name := ifaceName(want)
	if name == "any" || ifaceName(got) == name {
		return
	}
	ck := c.Checker
	text, _ := (Ctx{Checker: ck}).typeText(got)
	key := text + " as " + name
	if ck.Fulfilled[key] {
		return
	}
	if ck.Fulfilled == nil {
		ck.Fulfilled = map[string]bool{}
	}
	list := ck.methodsOf(name)
	var funcs []func()
	for _, m := range list {
		short := shortName(m.Decl.Name)
		path, g := ck.promoted(at, got, short)
		if g == nil && ck.goHas(text, short) {
			continue // believed, as all that the contracts of a library say
		}
		if g == nil {
			why := ""
			if p, ok := got.(VPrim); ok && (strings.HasPrefix(p.Op, opaque) || isPointer(p)) && strings.Contains(text, ".") {
				why = ", as far as gocube knows. If it does, say so: trusted func (x " + text + ") " + short + "(...)"
			}
			fail(at, "%s has no method %s, so it can't be used as %s%s", text, short, name, why)
		}
		if g == m {
			continue
		}
		if _, ptr := g.Decl.Params[0].Type.(*Deref); ptr && !isPointer(got) && !isIface(got) && len(path) == 0 {
			fail(at, "%s needs a pointer, so use &: only *%s can be used as %s", short, text, name)
		}
		if m.Decl.Pure && !g.Decl.Pure && g.Decl.Kind != "pure" && name != "error" {
			fail(at, "%s.%s is pure, and %s.%s isn't", name, short, text, short)
		}
		funcs = append(funcs, func() { ck.throughIface(at, got, want, text, m) })
	}
	ck.fulfilsMore(at, got, text, name)
	ck.Fulfilled[key] = true
	ck.Bodies = append(ck.Bodies, funcs...)
}

// throughIface checks that a method of got keeps the contract of m, a method of want.
func (ck *Checker) throughIface(at token.Pos, got, want Value, text string, m *Global) {
	short, iface := shortName(m.Decl.Name), ifaceName(want)
	d := &Decl{Kind: "checked", At: at, Method: true, Name: m.Decl.Name + " of " + text, Requires: m.Decl.Requires, Ensures: m.Decl.Ensures, Results: m.Decl.Results, Rest: m.Decl.Rest}
	if len(d.Results) == 0 && m.Decl.Pure { // error.Error
		d.Results = []Param{{Name: "_", Type: &Ident{At: at, Name: "string"}}}
	}
	x := &Ident{At: at, Name: "·x"}
	d.Params = []Param{{Name: x.Name, Type: &Known{at, got, VUniv{Level: 0}}}}
	call := &Call{Fn: &Sel{X: x, At: at, Name: short}, End: at, Spread: d.Rest}
	for i, p := range m.Decl.Params[1:] {
		if p.Name == "_" {
			p.Name = "·" + string(rune('a'+i))
		}
		d.Params = append(d.Params, p)
		call.Args = append(call.Args, &Ident{At: at, Name: p.Name})
	}
	d.Body = &Block{End: at, List: []Stmt{&Return{At: at, X: call}}}
	if len(d.Results) == 0 {
		d.Body.List = []Stmt{&Do{Call: call}}
	}
	ck.hiddenBy(at, got, text, m)
	ck.Through = true
	err := try(func() {
		c := ck.newCtx(d)
		c.Facts = ck.Axioms
		self := func() {
			v := c.Env[0]
			if !isIface(got) {
				v = prim("boxed", VLit{text}, v)
			}
			c = c.add(Local{Name: m.Decl.Params[0].Name, Type: want, ID: c.level()}, v)
		}
		for i, p := range d.Params {
			t, _ := c.domain(p.Type)
			c = c.bind(p.Name, eval(c.Env, t))
			if i == 0 {
				self()
			}
		}
		want := eval(c.Env, c.resultType(d))
		d.Before = func(c Ctx) Ctx {
			c = c.ownGhosts(m.Decl)
			if isPointer(got) {
				if ck.isFree(iface) {
					return c.foundIn(c.Env[0], got.(VPrim).Args[0], nil)
				}
				if !ck.toleratesNil(got) {
					c = c.assume(prim("same", c.Env[0], null(got)), false)
				}
			}
			return c
		}
		fuel = 100000
		ck.bodyOf(d, c, resultNames(d), want, results(want))
	})
	ck.Through = false
	if err != nil {
		if strings.HasPrefix(err.Msg, "type mismatch") {
			fail(at, "%s.%s has other parameters or results than %s.%s", text, short, iface, short)
		}
		what := "keep the contract of"
		if ck.isFree(iface) && isPointer(got) {
			what = "do without the right to change memory, as in"
		}
		fail(at, "%s can't be used as %s, because its method %s doesn't %s %s.%s: %s", text, iface, short, what, iface, short, err.Msg)
	}
	if l := ck.Logs[m.Decl.Name]; l != nil && ck.Logs[d.Name] != nil {
		k := &called{fn: d.Name, vals: make([]Value, len(d.Params)), args: make([]string, len(d.Params)), results: make([]string, len(d.Results))}
		for i := range k.args {
			k.args[i] = "param " + string(rune('0'+i))
		}
		for i := range k.results {
			k.results[i] = "result " + string(rune('0'+i))
		}
		l.waits = append(l.waits, &wait{at: at, who: m.Decl.Name, call: k, main: true})
	}
}

// ---- Taking it out again

// holds says that the value in x has the type that is called tag.
func holds(tag string, x Value) Value { return prim("same", prim("kind", x), VLit{tag}) }

// assert gives the value and the ok of x.(T), and T.
func (c Ctx) typeAssert(e *TypeAssert) (out Ctx, v, ok, ty Value) {
	if e.Type == nil {
		fail(e.At, ".(type) only makes sense in a switch")
	}
	t, from := c.peek(e.X)
	x := eval(c.Env, t)
	if !isIface(from) {
		fail(e.At, "only an interface can be asked for the type of what is in it, but this has type %s", c.show(from))
	}
	target, _ := c.typ(e.Type)
	ty = eval(c.Env, target)
	if isIface(ty) {
		name := ifaceName(ty)
		c.asks(e.At, ty)
		ok = prim(opaque+"has the methods of "+name, x)
		if name == "any" {
			ok = negate(prim("same", x, null(from)))
		}
		if c.isFree(name) != c.isFree(ifaceName(from)) {
			fail(e.At, "%s and %s differ in who may use the memory in them, so this doesn't work yet", c.show(from), c.show(ty))
		}
		return c.assume(either(negate(ok), negate(prim("same", x, null(from)))), true), x, ok, ty
	}
	for _, m := range c.methodsOf(ifaceName(from)) {
		short := shortName(m.Decl.Name)
		path, g := c.promoted(e.At, ty, short)
		ptr := false
		if g != nil {
			_, ptr = g.Decl.Params[0].Type.(*Deref)
		}
		if text, _ := (Ctx{Checker: c.Checker}).typeText(ty); g == nil && c.goHas(text, short) {
			continue
		}
		if g == nil || ptr && !isPointer(ty) && len(path) == 0 {
			fail(e.Type.Pos(), "a %s is never in a %s, because it has no method %s", c.show(ty), c.show(from), short)
		}
	}
	tag, known := c.tag(ty)
	if !known {
		fail(e.Type.Pos(), "this type isn't known while checking, so nothing can be asked about it")
	}
	ok = holds(tag, x)
	v = prim("unboxed", VLit{tag}, x)
	if r := inRange(ty, v); r != nil {
		c = c.assume(either(negate(ok), r), true)
	}
	if !isPointer(ty) || !c.Owner || c.Spec {
		return c, v, ok, ty
	}
	elem := ty.(VPrim).Args[0]
	if b, isBox := x.(VPrim); isBox && b.Op == "boxed" {
		return c, v, ok, ty // it's known where that came from
	}
	if i := c.find(x); i >= 0 && equal(c.level(), c.Held[i].Type, inside) {
		m := c.Held[i]
		if m.Frozen {
			return c.foundIn(v, elem, either(m.Unless, negate(ok))), v, ok, ty
		}
		if guarded(elem) {
			fail(e.At, "%s has a requires about memory that belongs to it, and that isn't known here", c.show(elem))
		}
		c.Held = append([]cell(nil), c.Held...)
		c.Held[i].Unless = either(m.Unless, ok)
		c = c.hidden("*"+c.show(v), elem)
		c = c.hold(cell{Ptr: v, Val: c.Env[c.level()-1], Type: elem, Read: m.Read, Unless: either(m.Unless, negate(ok)), Parent: m.Parent})
		return c.assume(either(negate(ok), negate(prim("same", v, null(ty)))), true), v, ok, ty
	}
	if (isFixed(from) || c.isFree(ifaceName(from))) && !slices.ContainsFunc(c.Unfree, func(u Value) bool { return equal(c.level(), u, x) }) {
		return c.foundIn(v, elem, negate(ok)), v, ok, ty
	}
	return c, v, ok, ty
}

// asserted handles x.(T) without ok.
func (c Ctx) asserted(e *TypeAssert) (Ctx, Value, Value) {
	c, v, ok, ty := c.typeAssert(e)
	c.mustProve(e.At, "that this is a "+c.show(ty)+". Otherwise this panics, and with v, ok := it wouldn't", ok)
	return c, v, ty
}

// commaType handles v, ok := x.(T).
func (c Ctx) commaType(s *Assign, e *TypeAssert, next func(Ctx) Term) Term {
	c, v, ok, ty := c.typeAssert(e)
	zero := c.zero(ty)
	if zero == nil {
		zero = prim("zero", ty)
	}
	x := v
	return c.commaPair(s, choose(ok, func() Value { return x }, func() Value { return zero }), ok, ty, next)
}

// crossChecks looks at each value that is in some interface, and each interface that one is
// asked for: does it keep that contract, if it has these methods?
func (ck *Checker) crossChecks() {
	c := ck.newCtx(&Decl{})
	c.comparesInside()
	for _, t := range ck.InIfaces {
		for _, name := range slices.Sorted(maps.Keys(ck.Compares)) {
			if ck.comparable(t) || c.neverIn(t, name) {
				continue
			}
			fail(ck.Compares[name], "this compares two interfaces, and somewhere a %s is put in one. If both are that, Go panics, or doesn't say what one would think, because of what is in it (a slice, a map, a func or a float). Use errors.Is, or compare something else", c.show(t))
		}
		if ck.Printed.IsValid() && isPointer(t) && hasMutex(t.(VPrim).Args[0]) && ck.ownMethod(t, "String") == nil && ck.ownMethod(t, "Error") == nil {
			fail(ck.Printed, "this could print what is behind a %s, which somewhere is put in an interface, and then it reads that without its lock. Give that a method String, or print something else", c.show(t))
		}
	}
	for _, w := range ck.AskedFor {
		for _, t := range ck.InIfaces {
			all := true
			for _, m := range ck.methodsOf(ifaceName(w)) {
				_, g := ck.promoted(ck.AskedAt[ifaceName(w)], t, shortName(m.Decl.Name))
				all = all && g != nil
			}
			if all {
				c.fulfils(ck.AskedAt[ifaceName(w)], t, w)
			}
		}
	}
	ck.noneHidden()
}

// ifacePrim computes with values in interfaces.
func ifacePrim(op string, args []Value) Value {
	switch op {
	case "kind":
		switch x := args[0].(type) {
		case VIf:
			return choose(x.Cond, func() Value { return prim(op, x.Then) }, func() Value { return prim(op, x.Else) })
		case VPrim:
			if x.Op == "boxed" {
				return x.Args[0]
			}
			if x.Op == "nil" {
				return VLit{""}
			}
		}
		return VPrim{Op: op, Args: args}
	case "unboxed":
		switch x := args[1].(type) {
		case VIf:
			return choose(x.Cond, func() Value { return prim(op, args[0], x.Then) }, func() Value { return prim(op, args[0], x.Else) })
		case VPrim:
			if x.Op == "boxed" && identical(x.Args[0], args[0]) {
				return x.Args[1]
			}
		}
		return VPrim{Op: op, Args: args}
	case "boxed":
		return VPrim{Op: op, Args: args}
	case "frozen":
		if x, ok := args[0].(VIf); ok {
			return choose(x.Cond, func() Value { return prim(op, x.Then, args[1]) }, func() Value { return prim(op, x.Else, args[1]) })
		}
		return VPrim{Op: op, Args: args}
	case "same":
		x, ok1 := args[0].(VPrim)
		y, ok2 := args[1].(VPrim)
		if ok1 && ok2 && (x.Op == "boxed" && y.Op == "nil" || x.Op == "nil" && y.Op == "boxed") {
			return VLit{false}
		}
		if ok1 && ok2 && x.Op == "boxed" && y.Op == "boxed" && !identical(x.Args[0], y.Args[0]) {
			return VLit{false}
		}
	}
	return nil
}

// newList makes an empty list for Ctx.Gave. The Checker holds on to all of them, because Go
// 1.27.5 sometimes stops with "found pointer to free object" otherwise. That's probably
// https://go.dev/issue/82394: errors are panics here.
func (ck *Checker) newList() *[]given {
	if len(ck.Lists) == 0 || len(ck.Lists[len(ck.Lists)-1]) == cap(ck.Lists[len(ck.Lists)-1]) {
		ck.Lists = append(ck.Lists, make([][]given, 0, 256))
	}
	last := &ck.Lists[len(ck.Lists)-1]
	*last = append(*last, nil)
	return &(*last)[len(*last)-1]
}
