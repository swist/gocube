package main

// trusted.go: code that nobody checks, such as Go's own library.
//
//	trusted type time.Time
//	trusted type time.Month int    also says what it is
//	trusted type ctrl.Request = reconcile.Request
//	trusted var context.Canceled error
//		ensures context.Canceled != nil
//	trusted pure func errors.Is(err, target error) bool
//		ensures err != target || result
//	trusted func (ctx context.Context) Err() error
//	trusted const http.StatusOK = 200
//
// The checker believes what these say, and knows nothing else about them. They
// are what you have to read when you want to know what a proof rests on, next to
// the checker itself. A pure one always gives the same answer to the same
// arguments, so contracts can use it. Any other may answer differently each time.
//
// All of it is erased. What's left is a line that makes the Go compiler compare
// the signature with the real one.

import (
	"go/token"
	"slices"
	"strconv"
	"strings"
)

// opaque starts the name of everything that the theory can't look into.
const opaque = "trusted:"

// namesOf lists what to hand on to call the same func again, or "" if something has no name.
func namesOf(params []Param) string {
	var names []string
	for _, x := range params {
		if x.Name == "" || x.Name == "_" {
			return ""
		}
		if _, ok := x.Type.(*Ellipsis); ok {
			x.Name += "..."
		}
		names = append(names, x.Name)
	}
	return strings.Join(names, ", ")
}

func (p *parser) trusted(d *Decl, from int) {
	if t := p.peek(); t.kind == token.IDENT && t.lit == "pure" {
		p.next()
		d.Pure = true
	}
	check := ""
	t := p.peek()
	if t.kind == token.IDENT && t.lit == "proof" { // only for contracts, so there's nothing like it in Go
		d.Pure, d.Proof, t.kind = true, true, token.FUNC
	}
	p.next()
	switch t.kind {
	case token.TYPE:
		d.Sort = "type"
		d.Name = p.qualifiedName()
		d.NameTok = p.i - 1
		x, open := d.Name, "func _("
		if at := p.i; p.isTemplate(at) {
			p.next()
			d.TParams = p.params(token.RBRACK)
			d.Template = true
			var names []string
			for _, t := range d.TParams {
				names = append(names, t.Name)
			}
			x += "[" + strings.Join(names, ", ") + "]"
			open = "func _" + p.between(at) + "("
			if p.generic == nil {
				p.generic = map[string]string{}
			}
			p.generic[d.Name] = p.between(at)
		}
		check = "var _ " + d.Name
		if d.Template {
			check = open + "x " + x + ") { }"
		}
		if p.got(token.STRUCT) {
			// Go has to agree about the fields that are written down. It may have more.
			erased := len(p.erase)
			p.bundle(d)
			p.erase = p.erase[:erased]
			d.Kind, d.Sort = "trusted", "struct"
			check = open + "x " + x + ") { "
			for _, f := range d.Fields {
				check += "var _ *" + f.Text + " = &x." + f.Name + "; "
			}
			p.erase = append(p.erase, span{from, p.endOf(d.Last), check + "}; "})
			return
		}
		if t := p.peek(); t.kind == token.IDENT && t.lit == "shared" && p.toks[p.i+1].kind == token.SEMICOLON {
			p.next()
			d.Shared = true
		}
		if p.got(token.ASSIGN) { // the same type under another name
			at := p.i
			d.Result, d.Alias = p.typ(), true
			check = "var _ = (*" + d.Name + ")((*" + p.between(at) + ")(nil))"
		} else if t := p.peek(); t.kind != token.SEMICOLON && t.kind != token.EOF { // Go has to agree that it's that
			at := p.i
			d.Result = p.typ()
			check = "var _ = (*" + p.between(at) + ")((*" + d.Name + ")(nil))"
		}
	case token.VAR:
		d.Sort = "var"
		d.Name = p.qualifiedName()
		at := p.i
		d.NameTok = p.i - 1
		d.Result = p.typ()
		check = "var _ " + p.between(at) + " = " + d.Name
		d.Ensures = p.contract("ensures")["ensures"]
	case token.CONST:
		d.Sort = "const"
		first := p.i
		name := p.qualifiedName()
		k := &Const{At: t.pos, Name: &Ident{At: t.pos, Name: name}}
		if p.peek().kind != token.ASSIGN {
			k.Type = p.typ()
		}
		p.want(token.ASSIGN)
		at := p.i
		k.X = p.expr()
		p.consts[name] = &constDecl{Const: k, toks: p.toks, first: first, last: p.i}
		// If they differ, false is there twice, and Go refuses that.
		check = "var _ = map[bool]int{false: 0, " + name + " == " + p.between(at) + ": 1}"
	case token.FUNC:
		d.Sort = "func"
		p.receiver(d)
		recv := ""
		if d.Method {
			recv = "(" + strings.TrimSpace(d.Params[0].Text) + ")."
			d.Name += p.want(token.IDENT).lit
		} else {
			d.Name = p.qualifiedName()
		}
		d.NameTok = p.i - 1
		tparams := p.i
		if p.got(token.LBRACK) {
			d.TParams = p.params(token.RBRACK)
		}
		brackets := p.between(tparams)
		if d.Method && len(d.TParams) > 0 {
			brackets = p.generic[strings.TrimSuffix(d.Name, "."+shortName(d.Name))]
		}
		p.want(token.LPAREN)
		d.Params = append(d.Params, p.params(token.RPAREN)...)
		written := d.Params
		if n := len(d.Params); n > 0 {
			if e, ok := d.Params[n-1].Type.(*Ellipsis); ok {
				if id, ok := e.Elem.(*Ident); ok && (id.Name == "any" || id.Name == anyName) {
					if d.Pure {
						fail(e.At, "a pure func can't end with ...any for now")
					}
					d.Any = true
					d.Params = d.Params[:n-1]
				}
			}
			written = slices.Clone(written)
			d.variadic()
		}
		var ins, outs []string
		for _, x := range written {
			ins = append(ins, x.Text)
		}
		p.results(d)
		for _, x := range d.Results {
			outs = append(outs, x.Text)
		}
		short := d.Name
		if d.Method {
			short = short[strings.LastIndex(short, ".")+1:]
		}
		check = "var _ func(" + strings.Join(ins, ", ") + ") (" + strings.Join(outs, ", ") + ") = " + recv + short
		if d.Method && d.Pure && !strings.HasPrefix(ins[0], "*") { // it may need a pointer in Go
			x := strings.Join(ins[1:], ", ")
			check = "func _(x " + ins[0] + ") { var _ func(" + x + ") (" + strings.Join(outs, ", ") + ") = x." + short + " }"
		}
		if len(d.TParams) > 0 {
			check = "func _" + brackets + "() { " + check + " }"
			// A call says as much, and lets sort.Slice, which takes an any, have a []T.
			if args := namesOf(written); args != "" && !d.Method && strings.Contains(d.Name, ".") {
				give := ""
				for i, x := range written {
					ins[i] = x.Name + " " + x.Text
				}
				if len(outs) > 0 {
					give = "return "
				}
				of := ""
				if !infers(d.TParams, written) {
					of = "[" + namesOf(d.TParams) + "]"
				}
				check = "func _" + brackets + "(" + strings.Join(ins, ", ") + ") (" + strings.Join(outs, ", ") + ") { " + give + short + of + "(" + args + ") }"
			}
		}
		c := p.contract("requires", "ensures", "preserves")
		d.Requires, d.Ensures = c["requires"], c["ensures"]
		if t := p.peek(); t.kind == token.LBRACE {
			d.bodyFits(t.pos)
			written := len(p.erase)
			d.Body = p.block()
			p.erase = p.erase[:written]
		}
		if d.Pure {
			if len(d.Results) != 1 {
				fail(t.pos, "a pure func needs one result")
			}
			d.Result = d.Results[0].Type
		}
	default:
		fail(t.pos, "expected func, type, var or const after trusted")
	}
	to := p.lastEnd()
	if d.Proof {
		p.erase = append(p.erase, span{from: from, to: to})
		p.endDecl()
		return
	}
	p.erase = append(p.erase, span{from, to, strings.ReplaceAll(check, "\n", " ") + " "})
	p.endDecl()
}

// infers reports whether Go can work out the type arguments of a call.
func infers(types, params []Param) bool {
	for _, t := range types {
		if !slices.ContainsFunc(params, func(p Param) bool { return mentionsIdent(p.Type, t.Name) }) {
			return false
		}
	}
	return true
}

// between gives the source from token i up to here, on one line.
func (p *parser) between(i int) string {
	return strings.TrimSpace(string(p.src[p.file.Offset(p.toks[i].pos):p.file.Offset(p.peek().pos)]))
}

// lastEnd is the offset just after the last token.
func (p *parser) lastEnd() int { return p.endOf(p.i - 1) }

func (p *parser) endOf(i int) int {
	t := p.toks[i]
	if t.lit != "" {
		return p.file.Offset(t.pos) + len(t.lit)
	}
	return p.file.Offset(t.pos) + len(t.kind.String())
}

// qualifiedName parses Name or pkg.Name.
func (p *parser) qualifiedName() string {
	name := p.want(token.IDENT).lit
	if p.got(token.PERIOD) {
		name += "." + p.want(token.IDENT).lit
	}
	return name
}

// receiver parses the (l *Log) of a method. The method is then called Log.Name,
// and l is its first parameter.
func (p *parser) receiver(d *Decl) {
	t := p.peek()
	if t.kind != token.LPAREN || d.Kind != "pure" && d.Kind != "checked" && d.Kind != "trusted" {
		return
	}
	p.next()
	d.Params = p.params(token.RPAREN)
	if len(d.Params) != 1 {
		fail(t.pos, "a method has one receiver")
	}
	x := d.Params[0].Type
	if ptr, ok := x.(*Deref); ok {
		x = ptr.X
	}
	if call, ok := x.(*Call); ok && call.Bracket { // (s *Stack[T]), and T is declared by that
		for _, a := range call.Args {
			id, ok := a.(*Ident)
			if !ok {
				fail(a.Pos(), "this has to be a new name for the type")
			}
			d.TParams = append(d.TParams, Param{Name: id.Name, Type: &Ident{At: id.At, Name: "any"}})
		}
		x = call.Fn
	}
	switch x := x.(type) {
	case *Ident:
		d.Name = x.Name + "."
	case *Sel:
		if pkg, ok := x.X.(*Ident); ok && d.Kind == "trusted" {
			d.Name = pkg.Name + "." + x.Name + "."
		}
	}
	if d.Name == "" {
		fail(t.pos, "methods only work on types without parameters for now")
	}
	d.Method = true
}

// results parses the results of a checked func: none, one, or several in ( ).
func (p *parser) results(d *Decl) {
	if t := p.peek(); t.kind == token.LPAREN {
		p.next()
		d.Results = p.params(token.RPAREN)
	} else if p.hasResult() && t.kind != token.EOF {
		at := p.i
		x := p.typ()
		d.Results = []Param{{Name: "_", Type: x, Text: p.between(at)}}
	}
}

// resultNames says what contracts call the results. Without names of their own,
// the first one is result. But the last one is err, if it is an error.
func resultNames(d *Decl) []string {
	taken := map[string]bool{}
	for _, p := range d.Params {
		taken[p.Name] = true
	}
	var names []string
	for i, r := range d.Results {
		name := r.Name
		if name == "_" {
			id, ok := r.Type.(*Ident)
			switch {
			case i == len(d.Results)-1 && ok && id.Name == "error" && !taken["err"]:
				name = "err"
			case i == 0:
				name = "result"
			default:
				name = "result" + strconv.Itoa(i+1)
			}
		}
		names = append(names, name)
	}
	return names
}

// ---- Checking

// trust adds a type or a variable that is only believed.
func (ck *Checker) trust(d *Decl) {
	if d.Sort == "struct" {
		ck.structure(d)
		ck.Globals[d.Name].Data.Partial = !d.Whole
		ck.Globals[d.Name].Data.Missing = d.Missing
		return
	}
	c := ck.newCtx(d)
	if d.Sort == "type" && d.Result != nil {
		t, l := c.typ(d.Result)
		v := eval(nil, t)
		if !d.Alias {
			v = withName(v, d.Name)
		}
		ck.Globals[d.Name] = &Global{Type: VUniv{Level: l}, Val: v, Decl: d}
		return
	}
	if d.Iface != nil {
		if ck.Ifaces == nil {
			ck.Ifaces = map[string]*Iface{}
		}
		ck.Ifaces[d.Name] = d.Iface
		ck.Globals[d.Name] = &Global{Type: VUniv{Level: 0}, Val: VPrim{Op: ifacePrefix + d.Name}, Decl: d}
		return
	}
	if d.Sort == "type" {
		if d.Shared {
			ck.ForAll[d.Name] = true
		}
		ck.Globals[d.Name] = &Global{Type: VUniv{Level: 0}, Val: VPrim{Op: opaque + d.Name}, Decl: d}
		return
	}
	t, _ := c.typ(d.Result)
	v := VPrim{Op: opaque + d.Name}
	ck.Globals[d.Name] = &Global{Type: eval(nil, t), Val: v, Decl: d}
	c.Spec = true
	for _, e := range d.Ensures {
		ck.Axioms = append(ck.Axioms, Fact{V: eval(nil, c.check(e, vBool)), Is: true})
	}
}

// answer is what a trusted pure func gives: a value that only it knows.
func answer(name string, arity int, args []Value) Value {
	if len(args) == arity {
		return prim(opaque+name, args...)
	}
	return VLam{"x", func(x Value) Value {
		return answer(name, arity, append(args[:len(args):len(args)], x))
	}}
}

// isNilable reports whether a type has the value nil that == can look for.
func isNilable(ty Value) bool {
	if isFunc(ty) {
		return true
	}
	p, ok := ty.(VPrim)
	return ok && (isPointer(ty) || isChan(ty) || isIface(p) || strings.HasPrefix(p.Op, opaque))
}

// qualified recognises errors.Is and time.Time, if they are declared as trusted.
func (c Ctx) qualified(e *Sel) *Ident {
	id, ok := e.X.(*Ident)
	if !ok || c.lookup(id.Name) >= 0 || c.Globals[id.Name+"."+e.Name] == nil {
		return nil
	}
	if g := c.Globals[id.Name+"."+e.Name]; g.Decl == nil || g.Decl.Method {
		return nil
	}
	return &Ident{At: id.At, Name: id.Name + "." + e.Name}
}

// ---- Methods

// typeName is the name that methods of a type go by.
func typeName(ty Value) string {
	if p, ok := ty.(VPrim); ok && isPointer(p) {
		ty = p.Args[0]
	}
	switch t := ty.(type) {
	case VData:
		return t.D.Name
	case VPrim:
		if t.Name != "" {
			return t.Name
		}
		if isIface(t) {
			return ifaceName(t)
		}
		if name, ok := strings.CutPrefix(t.Op, opaque); ok {
			return name
		}
		return t.Op
	}
	return ""
}

// hasMethod reports whether any type has a method of this name.
func (ck *Checker) hasMethod(name string) bool {
	for _, g := range ck.Globals {
		if g.Decl != nil && g.Decl.Method && strings.HasSuffix(g.Decl.Name, "."+name) {
			return true
		}
	}
	for _, t := range ck.Templates { // of one that wasn't needed yet
		if slices.ContainsFunc(t.methods, func(d *Decl) bool { return shortName(d.Name) == name }) {
			return true
		}
	}
	return false
}

// method turns x.M(y) into a call of the func T.M with the arguments x and y, and
// pkg.F(y) into one of pkg.F. For other calls it returns e.
func (c Ctx) method(e *Call) *Call { return c.pack(c.resolve(e)) }

// variadic turns a last parameter ...T into a slice.
func (d *Decl) variadic() {
	n := len(d.Params)
	if n == 0 {
		return
	}
	if e, ok := d.Params[n-1].Type.(*Ellipsis); ok {
		d.Params = append([]Param(nil), d.Params...)
		d.Params[n-1].Type = &Slice{e.At, e.Elem}
		d.Rest = true
	}
}

// pack puts the last arguments of a call in a slice, if the func ends with ...T.
func (c Ctx) pack(e *Call) *Call {
	id, ok := e.Fn.(*Ident)
	if !ok || e.Bracket || e.Spread || c.lookup(id.Name) >= 0 {
		return e
	}
	g := c.Globals[id.Name]
	if g == nil || g.Decl == nil || !g.Decl.Rest {
		return e
	}
	n := len(g.Decl.Params) - 1
	if len(e.Args) < n {
		fail(e.Pos(), "%s takes at least %s, not %d", id.Name, plural(n, "argument"), len(e.Args))
	}
	if len(g.Decl.TParams) > 0 {
		fail(e.Pos(), "%s ends with ... and has type parameters. So give it a slice for now, as in %s(xs...)", id.Name, id.Name)
	}
	ty := g.Type
	for range n {
		ty = ty.(VPi).Cod(VLit{true}) // a type never depends on an argument here
	}
	at := e.End
	if len(e.Args) > n {
		at = e.Args[n].Pos()
	}
	rest := &SliceLit{Type: &Slice{At: at}, Vals: e.Args[n:], Ty: ty.(VPi).Dom}
	return &Call{Fn: e.Fn, Args: append(e.Args[:n:n], rest), End: e.End, Spread: true}
}

// resolve says which func a call is about.
func (c Ctx) resolve(e *Call) *Call {
	if id := c.funcInstance(e); id != nil {
		return &Call{Fn: id, Args: e.Args, End: e.End, Spread: e.Spread}
	}
	if f, ok := e.Fn.(*Call); ok && f.Bracket && !e.Bracket { // pkg.F[T](x)
		if sel, ok := f.Fn.(*Sel); ok {
			if q := c.qualified(sel); q != nil {
				return &Call{Fn: &Call{Fn: q, Args: f.Args, Bracket: true, End: f.End}, Args: e.Args, End: e.End, Spread: e.Spread}
			}
		}
	}
	sel, ok := e.Fn.(*Sel)
	if !ok || e.Bracket {
		return e
	}
	if q := c.qualified(sel); q != nil {
		return &Call{Fn: q, Args: e.Args, End: e.End, Spread: e.Spread}
	}
	if sel.Name != "Error" && !c.hasMethod(sel.Name) {
		c.noContract(sel)
		return e
	}
	c.promote(sel)
	if m, ok := sel.X.(*Sel); ok && c.isMutexField(m) {
		return e
	}
	quiet := c
	quiet.Uses, quiet.Need = nil, nil
	x, ty := quiet.peek(sel.X)
	g := c.ownMethod(ty, sel.Name)
	if g == nil {
		c.noContract(sel)
		return e
	}
	name := g.Decl.Name
	if name == "error.Error" {
		c.mustProve(sel.At, "that this error isn't nil", negate(prim("same", eval(c.Env, x), null(ty))))
	}
	recv := sel.X
	_, wantPtr := g.Decl.Params[0].Type.(*Deref)
	switch {
	case wantPtr && !isPointer(ty):
		if !c.Owner || !isPlace(sel.X) {
			fail(sel.At, "%s needs a pointer, and this is a plain value. Make it with & first", sel.Name)
		}
		recv = &AddressOf{sel.At, sel.X}
	case !wantPtr && isPointer(ty):
		recv = &Deref{sel.X.Pos(), sel.X}
	}
	return &Call{Fn: &Ident{At: sel.At, Name: name}, Args: append([]Expr{recv}, e.Args...), End: e.End, Spread: e.Spread}
}

// noContract stops at x.M, if Go knows that method, but nobody said what it does.
func (c Ctx) noContract(sel *Sel) {
	if id, ok := sel.X.(*Ident); ok && c.lookup(id.Name) < 0 && c.Globals[id.Name] == nil && !c.Vars[id.Name] {
		return
	}
	quiet := c
	quiet.Uses, quiet.Need = nil, nil
	var ty Value
	if try(func() { _, ty = quiet.peek(sel.X) }) != nil {
		return
	}
	text, _ := (Ctx{Checker: c.Checker}).typeText(ty)
	text = strings.TrimPrefix(text, "*")
	if pkg, own, ok := strings.Cut(text, "."); ok && (c.goHas(text, sel.Name) || c.goHas("*"+text, sel.Name)) {
		fail(sel.At, "nobody said what %s of %s does. Go knows this much:  %s", sel.Name, text, c.hint(pkg, own+"."+sel.Name))
	}
}

// errorMethod is the one method that every error has.
var errorMethod = &Global{
	Type:  VPi{"err", VPrim{Op: "error"}, func(Value) Value { return VPrim{Op: "string"} }},
	Val:   answer("error.Error", 1, nil),
	Arity: 1,
	Decl: &Decl{Kind: "trusted", Sort: "func", Pure: true, Method: true, Name: "error.Error",
		Params: []Param{{Name: "err", Type: &Ident{Name: "error"}}}},
}
