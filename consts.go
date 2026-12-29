package main

// consts.go: constants.
//
//	const Big = 1 << 100
//	const Second Duration = 1e9
//
// Go works out constants before the program runs, with as many digits as it takes. So the
// checker does too, with the same package that the compiler uses. The result only becomes
// an int or a float64 where one is needed.
//
// The constants of a package need no word in front. Nothing can change them, so there is
// nothing to check about them.

import (
	"go/constant"
	"go/token"
	"strconv"
	"strings"
)

type (
	Lit struct { // a constant other than a small int or a string: 3.14, 'x', 2i, 1<<100
		At   token.Pos
		Val  constant.Value
		Kind token.Token // INT, FLOAT, CHAR or IMAG
	}
	Unary struct { // -X, +X or ^X
		At token.Pos
		Op token.Token
		X  Expr
	}
	Const struct { // const Name Type = X, in a func
		At   token.Pos
		Name *Ident
		Type Expr // or nil
		X    Expr
		Iota int64
	}
)

func (e *Lit) Pos() token.Pos   { return e.At }
func (e *Unary) Pos() token.Pos { return e.At }

// known is a constant that has been worked out.
type known struct {
	val  constant.Value
	kind token.Token // what it is if it has no type: INT, CHAR, FLOAT, IMAG, STRING, or IDENT for a bool
	ty   Value       // or nil
}

// constDecl is a constant of the package, or of another one.
type constDecl struct {
	*Const
	toks        []tok // of its file
	first, last int   // where it is in there, with the rest of its group
	done, busy  bool
	known       known
	err         *Error
}

func kindOf(k token.Token) string {
	switch k {
	case token.INT:
		return "int"
	case token.CHAR:
		return "int32"
	case token.FLOAT:
		return "float64"
	case token.IMAG:
		return "complex128"
	case token.STRING:
		return "string"
	}
	return "bool"
}

// typed gives the type that a constant has if nothing else is asked for.
func (k known) typed() Value {
	if k.ty != nil {
		return k.ty
	}
	return VPrim{Op: kindOf(k.kind)}
}

// constant works out e, if it is one.
func (c Ctx) constant(e Expr) (known, bool) {
	no := known{}
	switch e := e.(type) {
	case *Num:
		return known{constant.MakeInt64(e.N), token.INT, nil}, true
	case *Lit:
		return known{e.Val, e.Kind, nil}, true
	case *Str:
		s, err := strconv.Unquote(e.Lit)
		return known{constant.MakeString(s), token.STRING, nil}, err == nil
	case *Ident:
		if i := c.lookup(e.Name); i >= 0 {
			if k := c.Locals[i].Const; k != nil {
				return *k, true
			}
			return no, false
		}
		if e.Name == "iota" && c.Iota >= 0 && c.InConst {
			return known{constant.MakeInt64(c.Iota), token.INT, nil}, true
		}
		if e.Name == "true" || e.Name == "false" {
			return known{constant.MakeBool(e.Name == "true"), token.IDENT, nil}, true
		}
		if d := c.Consts[e.Name]; d != nil && c.Globals[e.Name] == nil {
			return c.constDecl(d), true
		}
	case *Sel:
		if id, ok := e.X.(*Ident); ok && c.lookup(id.Name) < 0 {
			if d := c.Consts[id.Name+"."+e.Name]; d != nil && c.Globals[id.Name+"."+e.Name] == nil {
				return c.constDecl(d), true
			}
		}
	case *Unary:
		x, ok := c.constant(e.X)
		if !ok || !isNumeric(x.val) {
			return no, false
		}
		var bits uint
		if x.ty != nil && isUnsigned(x.ty) && e.Op == token.XOR {
			bits = widthOf(x.ty)
		}
		if e.Op == token.XOR && constant.ToInt(x.val).Kind() != constant.Int {
			return no, false
		} else if e.Op == token.XOR {
			x.val = constant.ToInt(x.val)
		}
		x.val = constant.UnaryOp(e.Op, x.val, bits)
		return x, true
	case *Not:
		x, ok := c.constant(e.X)
		if !ok || x.val.Kind() != constant.Bool {
			return no, false
		}
		x.val = constant.MakeBool(!constant.BoolVal(x.val))
		return x, true
	case *Binary:
		return c.constBinary(e)
	case *Call:
		return c.constCall(e)
	}
	return no, false
}

func isNumeric(v constant.Value) bool {
	k := v.Kind()
	return k == constant.Int || k == constant.Float || k == constant.Complex
}

func widthOf(ty Value) uint {
	switch name := ty.(VPrim).Op; {
	case strings.HasSuffix(name, "8"):
		return 8
	case strings.HasSuffix(name, "16"):
		return 16
	case strings.HasSuffix(name, "32"):
		return 32
	}
	return 64
}

func (c Ctx) constDecl(d *constDecl) known {
	if d.busy {
		fail(d.At, "%s is defined with itself", d.Name.Name)
	}
	if !d.done {
		d.busy = true
		in := c.newCtx(&Decl{Proof: true})
		in.InConst, in.Iota = true, d.Iota
		d.err = try(func() { d.known = in.constOf(d.Const) })
		d.done, d.busy = true, false
	}
	if d.err != nil {
		panic(d.err)
	}
	return d.known
}

// constOf works out the value of a declaration.
func (c Ctx) constOf(s *Const) known {
	k, ok := c.constant(s.X)
	if !ok {
		fail(s.X.Pos(), "the checker can't work out this constant")
	}
	if s.Type != nil {
		t, _ := c.typ(s.Type)
		k = c.converted(s.X, k, eval(c.Env, t))
	}
	return k
}

// converted is k as a value of type ty. It fails if Go wouldn't allow it.
func (c Ctx) converted(e Expr, k known, ty Value) known {
	p, ok := ty.(VPrim)
	switch {
	case k.ty != nil && !equal(0, k.ty, ty):
	case ok && isNum(p) && isNumeric(k.val):
		v := constant.ToInt(k.val)
		if v.Kind() != constant.Int {
			fail(e.Pos(), "%s isn't a whole number, so it can't be used as %s", k.val, c.show(ty))
		}
		low, high := bounds(p.Op)
		if constant.Compare(v, token.LSS, low) || constant.Compare(v, token.GTR, high) {
			fail(e.Pos(), "%s doesn't fit in %s here, only %s up to %s", v.ExactString(), c.show(ty), low, high)
		}
		return known{v, token.INT, ty}
	case ok && isFloat(p) && isNumeric(k.val):
		v := constant.ToFloat(k.val)
		if v.Kind() != constant.Float && v.Kind() != constant.Int {
			fail(e.Pos(), "%s can't be used as %s", k.val, c.show(ty))
		}
		f, _ := constant.Float64Val(v)
		if p.Op == "float32" {
			g, _ := constant.Float32Val(v)
			f = float64(g)
		}
		if f-f != 0 {
			fail(e.Pos(), "%s doesn't fit in %s", k.val, c.show(ty))
		}
		return known{constant.MakeFloat64(f), token.FLOAT, ty}
	case ok && isComplex(p) && isNumeric(k.val):
		return known{constant.ToComplex(k.val), token.IMAG, ty}
	case ok && p.Op == "string" && k.val.Kind() == constant.String:
		return known{k.val, token.STRING, ty}
	case ok && p.Op == "bool" && k.val.Kind() == constant.Bool:
		return known{k.val, token.IDENT, ty}
	}
	fail(e.Pos(), "type mismatch\n    have  %s\n    want  %s", c.show(k.typed()), c.show(ty))
	return k
}

// bounds gives the smallest and the largest constant that the checker takes for a type. An
// int may have 32 bits, but if a constant doesn't fit in that, Go says so by itself.
func bounds(name string) (low, high constant.Value) {
	shift := func(n int64, by uint) constant.Value {
		return constant.Shift(constant.MakeInt64(n), token.SHL, by)
	}
	switch name {
	case "int", "int64":
		return shift(-1, 63), constant.BinaryOp(shift(1, 63), token.SUB, constant.MakeInt64(1))
	case "uint64":
		return constant.MakeInt64(0), constant.BinaryOp(shift(1, 64), token.SUB, constant.MakeInt64(1))
	case "uint":
		return constant.MakeInt64(0), constant.MakeInt64(1<<31 - 1)
	}
	return constant.MakeInt64(limits[name][0]), constant.MakeInt64(limits[name][1])
}

// term gives a constant as a value of the type that it has.
func (k known) term() Term {
	switch p := k.typed().(VPrim); {
	case isNum(p):
		if n, ok := constant.Int64Val(constant.ToInt(k.val)); ok {
			return TLit{n}
		}
		n, _ := constant.Uint64Val(constant.ToInt(k.val))
		return TLit{int64(n)} // the same bits
	case isFloat(p):
		f, _ := constant.Float64Val(k.val)
		return TLit{f}
	case isComplex(p):
		re, _ := constant.Float64Val(constant.Real(k.val))
		im, _ := constant.Float64Val(constant.Imag(k.val))
		return TLit{complex(re, im)}
	case p.Op == "string":
		return TLit{constant.StringVal(k.val)}
	}
	return TLit{constant.BoolVal(k.val)}
}

func (c Ctx) constBinary(e *Binary) (known, bool) {
	no := known{}
	l, ok := c.constant(e.L)
	if !ok {
		return no, false
	}
	r, ok := c.constant(e.R)
	if !ok {
		return no, false
	}
	if e.Op == token.SHL || e.Op == token.SHR {
		v, by := constant.ToInt(l.val), constant.ToInt(r.val)
		n, exact := constant.Uint64Val(by)
		if v.Kind() != constant.Int || by.Kind() != constant.Int || !exact || n > 1000 {
			return no, false
		}
		if l.val = constant.Shift(v, e.Op, uint(n)); l.kind != token.INT && l.kind != token.CHAR {
			l.kind = token.INT
		}
		if l.ty != nil {
			l = c.converted(e, l, l.ty)
		}
		return l, true
	}
	if isNumeric(l.val) != isNumeric(r.val) || !isNumeric(l.val) && l.val.Kind() != r.val.Kind() {
		return no, false
	}
	switch {
	case l.ty == nil && r.ty != nil:
		l = c.converted(e.L, l, r.ty)
	case l.ty != nil && r.ty == nil:
		r = c.converted(e.R, r, l.ty)
	}
	switch e.Op {
	case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
		if (l.val.Kind() == constant.Bool || l.val.Kind() == constant.Complex) && e.Op != token.EQL && e.Op != token.NEQ {
			return no, false
		}
		return known{constant.MakeBool(constant.Compare(l.val, e.Op, r.val)), token.IDENT, nil}, true
	case token.LAND, token.LOR:
		if l.val.Kind() != constant.Bool {
			return no, false
		}
		l.val = constant.BinaryOp(l.val, e.Op, r.val)
		return l, true
	case token.ADD:
	case token.SUB, token.MUL, token.QUO:
		if !isNumeric(l.val) {
			return no, false
		}
	case token.REM, token.AND, token.OR, token.XOR, token.AND_NOT:
		l.val, r.val = constant.ToInt(l.val), constant.ToInt(r.val)
		if l.val.Kind() != constant.Int || r.val.Kind() != constant.Int {
			return no, false
		}
	default:
		return no, false
	}
	if l.val.Kind() == constant.Bool {
		return no, false
	}
	kind := max(rank(l.kind), rank(r.kind))
	op := e.Op
	if (op == token.QUO || op == token.REM) && constant.Sign(r.val) == 0 {
		if l.val.Kind() == constant.Int && r.val.Kind() == constant.Int && kind <= rank(token.CHAR) {
			return no, false // which is reported as for any other divisor
		}
		fail(e.At, "Go refuses to divide a constant by 0")
	}
	whole := isNumeric(l.val) && kind <= rank(token.CHAR)
	if l.ty != nil {
		whole = isNum(l.ty)
	}
	if op == token.QUO && whole {
		op = token.QUO_ASSIGN // which is how that package divides ints
		l.val, r.val = constant.ToInt(l.val), constant.ToInt(r.val)
	}
	l.val = constant.BinaryOp(l.val, op, r.val)
	if rank(r.kind) > rank(l.kind) {
		l.kind = r.kind
	}
	if l.ty != nil {
		l = c.converted(e, l, l.ty)
	}
	return l, true
}

// rank orders the kinds of numbers. If two are mixed, the result is of the later one.
func rank(k token.Token) int {
	switch k {
	case token.CHAR:
		return 1
	case token.FLOAT:
		return 2
	case token.IMAG:
		return 3
	}
	return 0
}

// constCall handles T(x) for a constant x.
func (c Ctx) constCall(e *Call) (known, bool) {
	if e.Bracket || len(e.Args) != 1 {
		return known{}, false
	}
	switch f := e.Fn.(type) {
	case *Ident:
		if g := c.Globals[f.Name]; c.lookup(f.Name) >= 0 || !basic(f.Name) && (g == nil || !g.isType()) {
			if c.lookup(f.Name) < 0 && f.Name == "len" && g == nil {
				if x, ok := c.constant(e.Args[0]); ok && x.val.Kind() == constant.String {
					return known{constant.MakeInt64(int64(len(constant.StringVal(x.val)))), token.INT, vInt}, true
				}
			}
			return known{}, false
		}
	case *Sel:
		if q := c.qualified(f); q == nil || !c.Globals[q.Name].isType() {
			return known{}, false
		}
	default:
		return known{}, false
	}
	x, ok := c.constant(e.Args[0])
	if !ok {
		return known{}, false
	}
	t, _ := c.typ(e.Fn)
	p, ok := eval(c.Env, t).(VPrim)
	if !ok || !isNum(p) && !isFloat(p) && !isComplex(p) && p.Op != "string" && p.Op != "bool" || isNumeric(x.val) == (p.Op == "string" || p.Op == "bool") {
		return known{}, false
	}
	if isNum(p) && constant.ToInt(x.val).Kind() != constant.Int {
		fail(e.Args[0].Pos(), "%s isn't a whole number, and Go doesn't round constants", x.val)
	}
	x.ty = nil
	return c.converted(e.Args[0], x, p), true
}

// isType reports whether g is a type without parameters.
func (g *Global) isType() bool {
	_, ok := g.Type.(VUniv)
	return ok && g.Arity == 0
}

func basic(name string) bool {
	_, num := limits[name]
	switch name {
	case "string", "bool", "byte", "rune", "float32", "float64", "complex64", "complex128":
		return true
	}
	return num
}

// isConst reports whether e has to be looked at as a constant first.
func (c Ctx) isConst(e Expr) (known, bool) {
	switch e := e.(type) {
	case *Lit, *Unary, *Binary, *Sel, *Call:
	case *Ident:
		if e.Name == "true" || e.Name == "false" {
			return known{}, false
		}
	default:
		return known{}, false
	}
	return c.constant(e)
}

// untyped reports whether e is a constant that takes the type of whatever it's used with.
func (c Ctx) untyped(e Expr) bool {
	k, ok := c.constant(e)
	return ok && k.ty == nil
}

// ---- Syntax

// constGroup parses what comes after const: one constant, or several in ( ).
func (p *parser) constGroup(at token.Pos) (out []*Const) {
	var typ Expr
	var values []Expr
	list := func() (out []Expr) {
		for {
			if out = append(out, p.expr()); !p.got(token.COMMA) {
				return out
			}
		}
	}
	spec := func(iota int64) {
		ids, _ := p.names()
		if k := p.peek().kind; k == token.ASSIGN {
			p.next()
			typ, values = nil, list()
		} else if k != token.SEMICOLON && k != token.RPAREN { // if so, it's the same as above
			typ = p.typ()
			p.want(token.ASSIGN)
			values = list()
		}
		if len(values) != len(ids) {
			fail(ids[0].At, "%s but %s", plural(len(ids), "constant"), plural(len(values), "value"))
		}
		for i, id := range ids {
			out = append(out, &Const{id.At, id, typ, values[i], iota})
		}
	}
	if !p.got(token.LPAREN) {
		spec(0)
		return out
	}
	defer p.inside(false)()
	for iota := int64(0); p.peek().kind != token.RPAREN; iota++ {
		spec(iota)
		if !p.got(token.SEMICOLON) {
			break
		}
	}
	p.want(token.RPAREN)
	return out
}

// packageConsts notes the constants of the package, as far as they can be read. Nothing is
// erased.
func (p *parser) packageConsts() {
	start, erased := p.i, len(p.erase)
	at := p.next().pos
	var found []*Const
	if e := try(func() { found = p.constGroup(at) }); e != nil {
		p.i = start + 1 // whatever is wrong with it, Go will say so
	}
	p.erase = p.erase[:erased]
	for _, k := range found {
		if k.Name.Name != "_" {
			p.consts[k.Name.Name] = &constDecl{Const: k, toks: p.toks, first: start, last: p.i}
		}
	}
}

// constStmt handles const in a func.
func (c Ctx) constStmt(s *Const) Ctx {
	in := c
	in.InConst, in.Iota = true, s.Iota
	k := in.constOf(s)
	if s.Name.Name == "_" {
		return c
	}
	l := c.target(s.Name, true)
	l.Type, l.ID, l.Const = k.typed(), c.level(), &k
	return c.add(l, uncounted) // whoever uses it finds Const
}
