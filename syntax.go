package main

// syntax.go: the surface language. Tokens come from Go's own scanner, so
// comments, strings and semicolon insertion behave exactly as in Go.
//
// The superset adds a few words, special only at the start of a top-level
// declaration (where plain Go would report a syntax error, so no existing
// program changes meaning):
//
//	pure func F[A any](x A) A { return x }        kept, checked AND compiled
//	proof P[A any](x A) Path(A, x, x) { ... }     checked, then erased
//	pure type T[A any] = func(int) A             kept, and the checker sees it
//	data Option[A any] { None(); Some(x A) }     becomes a Go struct and funcs
//	checked func F(p *T) { p.X = 1 }             kept, and may change memory: see owns.go
//	trusted func os.Getpid() int                  erased, and believed: see trusted.go

import (
	"fmt"
	"go/constant"
	"go/scanner"
	"go/token"
	"maps"
	"slices"
	"strconv"
	"strings"
)

// Types and terms share one grammar: in dependent type theory a type is an
// expression like any other.
type Expr interface{ Pos() token.Pos }

type (
	Ident struct {
		At     token.Pos
		Name   string
		Inside bool // used by assigned: only a field of it is assigned to
	}
	Num struct { // an int, or an endpoint of the interval if 0 or 1
		At token.Pos
		N  int64
	}
	Call struct { // f(a, b) and also f[A, B]: both are application
		Fn      Expr
		Args    []Expr
		Bracket bool      // written with [ ], so it may also be xs[i]
		End     token.Pos // of the closing bracket
		Spread  bool      // f(xs...)
	}
	Sel struct { // X.Name, a field of a bundle
		X    Expr
		At   token.Pos // of Name
		Name string
	}
	Part struct { // X[From:To] or X[From:To:Max]
		X             Expr
		At            token.Pos // of the bracket
		From, To, Max Expr      // or nil
	}
	Slice struct { // []Elem
		At   token.Pos
		Elem Expr
	}
	Not struct {
		At token.Pos
		X  Expr
	}
	TypeAssert struct { // X.(Type), or X.(type) if Type is nil
		X    Expr
		At   token.Pos
		Type Expr
	}
	Deref struct { // *X: what a pointer points to, or the type of pointers to X
		At token.Pos
		X  Expr
	}
	AddressOf struct { // &X, where X is a struct literal
		At token.Pos
		X  Expr
	}
	Binary struct {
		At   token.Pos // of the operator
		Op   token.Token
		L, R Expr
	}
	FuncType struct { // func(x A) B, where B may mention x
		At     token.Pos
		Params []Param // func[A any](x A) B has A here too
		Result Expr
	}
	FuncLit struct { // func(x A) B { return e }
		Type *FuncType
		Body *Block
	}
	Routine struct { // func() { ... }, for wg.Go and go
		At   token.Pos
		Body *Block
	}
	Str struct { // a string literal
		At  token.Pos
		Lit string
	}
	SliceLit struct { // []T{x, y}
		Type  *Slice
		Array *ArrayType // if it's an array
		Keys  []Expr     // nil, or the index before each value, which may be nil
		Vals  []Expr
		Ty    Value // or its type, if that isn't written anywhere
	}
	Tuple struct { // in return x, y
		List []Expr
	}
	Known struct { // something that was worked out already, see hoist.go
		At    token.Pos
		V, Ty Value
	}
	StructLit struct { // Slot{Length: 3, Index: 1}
		Type   Expr
		Names  []*Ident // empty if the values are in order, without names
		Values []Expr
		Keys   []Expr // instead of Names, if they aren't all names
		End    token.Pos
	}
)

func (e *Ident) Pos() token.Pos      { return e.At }
func (e *Num) Pos() token.Pos        { return e.At }
func (e *Call) Pos() token.Pos       { return e.Fn.Pos() }
func (e *Sel) Pos() token.Pos        { return e.X.Pos() }
func (e *Slice) Pos() token.Pos      { return e.At }
func (e *Part) Pos() token.Pos       { return e.X.Pos() }
func (e *Not) Pos() token.Pos        { return e.At }
func (e *TypeAssert) Pos() token.Pos { return e.X.Pos() }
func (e *Deref) Pos() token.Pos      { return e.At }
func (e *AddressOf) Pos() token.Pos  { return e.At }
func (e *Binary) Pos() token.Pos     { return e.L.Pos() }
func (e *FuncType) Pos() token.Pos   { return e.At }
func (e *FuncLit) Pos() token.Pos    { return e.Type.At }
func (e *Routine) Pos() token.Pos    { return e.At }
func (e *StructLit) Pos() token.Pos  { return e.Type.Pos() }
func (e *Str) Pos() token.Pos        { return e.At }
func (e *SliceLit) Pos() token.Pos   { return e.Type.At }
func (e *Tuple) Pos() token.Pos      { return e.List[0].Pos() }
func (e *Known) Pos() token.Pos      { return e.At }

type Param struct {
	Name string
	Type Expr
	Text string // the type as written
}

// Statements.
type Stmt interface{}

type (
	Block struct {
		List []Stmt
		End  token.Pos // the closing brace
	}
	Return struct { // X is nil for a return without a value
		At token.Pos
		X  Expr
	}
	Assign struct { // x, y := a, b or x, y = a, b
		At     token.Pos
		Define bool
		Names  []*Ident
		Values []Expr
		Type   Expr // for var x T = a
		Box    bool // it changes what x points to, see box.go
	}
	Store struct { // p.X = v or *p = v
		At    token.Pos
		Place Expr // made of Ident, Sel and Deref, or xs[i]
		Value Expr
	}
	Do struct{ Call Expr } // a call on its own line
	Go struct {            // go f(x) or go func() { ... }()
		At   token.Pos
		Call *Call
	}
	Defer struct {
		At   token.Pos
		Call *Call
	}
	Var struct { // var wg sync.WaitGroup
		At   token.Pos
		Name *Ident
		Type Expr
		As   *Assign // see mutexVar

		ErrGroup bool // see errgroup.go
	}
	Assert struct { // assert x > 0, which is erased
		At token.Pos
		X  Expr
	}
	If struct {
		At   token.Pos
		Init Stmt // may be nil
		Cond Expr
		Then *Block
		Else []Stmt
	}
	For struct {
		At         token.Pos
		Init, Post Stmt // may be nil
		Cond       Expr
		Invariants []Expr
		Decreases  Expr // nil: work it out from Cond
		Until      Expr // it ends some time after this has ended, or nil
		Finite     bool // it goes through something that has an end
		Body       *Block
		Label      string
	}
	Range struct { // for Key, Value := range Over
		Key, Value *Ident // may be nil
		Over       Expr
		Loop       *For // At, Invariants, Decreases and Body
	}
	Switch struct { // on a data type
		At    token.Pos
		X     Expr
		Cases []Case
	}
	Jump struct { // break or continue
		At    token.Pos
		Go    token.Token
		Label string
	}
	Breakable struct { // a switch with a break that leaves it
		Body  *Block
		Label string
	}
	Several struct{ List []Stmt } // only while parsing: these are part of the block around it
)

type Case struct {
	Con   *Ident
	Names []*Ident
	Dims  []*Ident // for a path constructor
	Body  *Block
}

// Con is a constructor of a data type.
type Con struct {
	At     token.Pos
	Name   string
	Fields []Param
	Text   []string // the fields' types, as written
	Path   Expr     // for a path constructor, the Path that it is
	Tag    int      // its position in the data type
}

type Decl struct {
	Kind string // pure, checked, trusted, proof, type, data, bundle, struct or value
	Cons []*Con // for data
	// Token indexes, for generating copies: the start, the name, the type
	// parameters' brackets, and one past the end.
	First, NameTok, Open, Close, Last int

	At      token.Pos
	Proof   bool // false: a pure func
	Name    string
	TParams []Param // the [A any] part
	Params  []Param
	Result  Expr    // nil for a checked func without one, or with several
	Results []Param // of a checked func
	Shared  bool    // trusted type T shared: it sees to it itself that several goroutines can use it
	Method  bool    // the first of Params is the receiver, and Name is Type.Method
	Sort    string  // func, type or var, for something trusted
	Pure    bool    // for a trusted func: it always gives the same answer
	New     bool    // for a type: it isn't just another name, as with =
	Any     bool    // for a trusted func: it takes any other arguments too, as with ...any
	Rest    bool    // it ends with a parameter ...T
	Body    *Block  // nil if it's trusted
	Boxed   bool    // findBoxes was here
	Classic bool    // and so was classicGo

	Requires, Ensures []Expr

	Settles, Decreases Expr // for a Reconcile, see settles.go
	Finalizes          Expr // and see finalizes.go

	Fields []Field // of a bundle or a value, see bundle.go

	toks    []tok    // of its file, which First and the like are about
	Std     bool     // it's from std, see std.go
	Alias   bool     // trusted type A = B
	Whole   bool     // a trusted struct that has no other fields
	Missing []string // and which others it has, if Go knows

	Stop     int  // one past the end of an interface, where Last is only about its name
	Template bool // it's a trusted type with parameters, or a method of one, see templates.go
	X        Expr // the value of a variable, see vars.go

	Changes bool // it's a variable that funcs write to, see globals.go

	Iface  *Iface        // it's an interface
	Before func(Ctx) Ctx // what is known before its contract, see throughIface
}

// span is a byte range to blank out when erasing. If put is set, that text is
// inserted in front of the blanks.
type span struct {
	from, to int
	put      string
}

type tok struct {
	pos  token.Pos
	kind token.Token
	lit  string
}

type parser struct {
	file *token.File
	src  []byte
	toks []tok
	i    int

	erase []span
	cons  map[string]*Con // constructors declared so far

	consts  map[string]*constDecl // the package's constants
	imports []imported

	// In a header, such as that of an if, a { opens the body. As in Go, a struct
	// literal there needs ( ) around it.
	header  bool
	unnamed map[string]*Decl // structs without a name
	elem    bool             // in the T of []T(x), which isn't T(x)

	generic  map[string]string // the [T comparable] of each trusted type
	anyValue bool              // any is an interface here, see interfaces.go
}

type Error struct {
	Pos token.Pos
	Msg string
}

func fail(pos token.Pos, format string, args ...any) {
	panic(&Error{pos, fmt.Sprintf(format, args...)})
}

func (p *parser) peek() tok { return p.toks[p.i] }
func (p *parser) next() tok {
	t := p.toks[p.i]
	if t.kind != token.EOF {
		p.i++
	}
	return t
}
func (p *parser) got(k token.Token) bool {
	if p.peek().kind == k {
		p.next()
		return true
	}
	return false
}
func (p *parser) want(k token.Token) tok {
	t := p.next()
	if t.kind != k {
		what := t.kind.String()
		if t.kind == token.SEMICOLON && t.lit == "\n" {
			what = "end of line"
		} else if t.kind == token.IDENT {
			what = t.lit
		}
		fail(t.pos, "expected %s, found %s", k, what)
	}
	return t
}

// parseFile finds the pure and proof declarations, and the spans to erase.
// Everything else is skipped: it is the Go compiler's business.
func parseFile(file *token.File, src []byte, cons map[string]*Con) (decls []*Decl, p *parser) {
	return parseWith(file, src, cons, nil)
}

// parseWith is parseFile, where packages can get other names. rename has the name of the
// file's own package, and its imports.
func parseWith(file *token.File, src []byte, cons map[string]*Con, rename func(string, []imported) map[string]string) (decls []*Decl, p *parser) {
	p = &parser{file: file, src: src, cons: cons, consts: map[string]*constDecl{}}
	var s scanner.Scanner
	s.Init(file, src, func(pos token.Position, msg string) {
		fail(file.Pos(pos.Offset), "%s", msg)
	}, 0)
	for {
		pos, kind, lit := s.Scan()
		p.toks = append(p.toks, tok{pos, kind, lit})
		if kind == token.EOF {
			break
		}
	}
	p.imports = imports(p.toks)
	if rename != nil {
		as := rename(p.toks[1].lit, p.imports)
		for i, t := range p.toks {
			if to, ok := as[t.lit]; ok && t.kind == token.IDENT && p.toks[i+1].kind == token.PERIOD && p.toks[i-1].kind != token.PERIOD {
				p.toks[i].lit = to
			}
		}
	}
	defer func() {
		for _, d := range decls {
			d.toks = p.toks
		}
		for _, name := range slices.Sorted(maps.Keys(p.unnamed)) {
			decls = append([]*Decl{p.unnamed[name]}, decls...)
		}
	}()
	depth, start := 0, true
	for p.peek().kind != token.EOF {
		t := p.peek()
		if depth == 0 && start && t.kind == token.IDENT && (t.lit == "pure" || t.lit == "checked" || t.lit == "trusted" || t.lit == "proof" || t.lit == "data") && p.isDecl() {
			p.next()
			d := &Decl{At: t.pos, Kind: t.lit, Proof: t.lit == "proof", First: p.i}
			if p.peek().kind == token.VAR && (t.lit == "pure" || t.lit == "checked") {
				d.Changes = t.lit == "checked"
				if p.next(); d.Changes || !p.isValue() {
					p.erase = append(p.erase, span{from: file.Offset(t.pos), to: file.Offset(t.pos) + len(t.lit)})
					decls = append(decls, p.packageVars(*d)...)
					continue
				}
				p.i--
			}
			from := file.Offset(t.pos)
			to := from + len(t.lit)
			if t.lit == "proof" && p.peek().kind == token.VAR { // see ghosts.go
				p.next()
				d.Changes, d.Kind = true, "var"
				d.NameTok = p.i
				d.Name = p.want(token.IDENT).lit
				d.Result = p.typ()
				d.Last = p.i
				p.erase = append(p.erase, span{from: from, to: p.lastEnd()})
				p.endDecl()
				decls = append(decls, d)
				continue
			}
			if (d.Kind == "pure" || d.Kind == "trusted") && p.isInterface() {
				if d.Kind == "pure" {
					p.erase = append(p.erase, span{from: from, to: to})
				}
				start := p.i
				decls = append(decls, p.interfaceDecl(d)...)
				if strings.Contains(d.Name, ".") {
					p.checkInterface(from, start, d.Iface.Open)
				}
				continue
			}
			p.anyValue = d.Kind == "checked" || d.Kind == "trusted"
			if d.Kind == "pure" && !p.got(token.FUNC) {
				if d.Kind = "value"; !p.got(token.VAR) {
					p.want(token.TYPE)
					d.Kind = "type"
				}
			}
			if d.Kind == "checked" {
				p.want(token.FUNC)
			}
			if d.Kind == "trusted" {
				p.trusted(d, from)
				if d.Sort == "const" {
					continue
				}
				d.Last = p.i
				decls = append(decls, d)
				continue
			}
			mark := len(p.erase)
			p.erase = append(p.erase, span{from: from, to: to})
			end := p.decl(d)
			if d.Proof {
				// All of it goes, whatever is inside.
				p.erase = append(p.erase[:mark], span{from: from, to: file.Offset(end) + 1})
			}
			if d.Kind == "data" {
				p.erase = append(p.erase[:mark], span{from, file.Offset(end) + 1, d.goText()})
			}
			d.Last = p.i
			if p.toks[p.i-1].kind == token.SEMICOLON {
				d.Last--
			}
			decls = append(decls, d)
			continue
		}
		if depth == 0 && start && t.kind == token.CONST {
			p.packageConsts()
			start = false
			continue
		}
		switch t.kind {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			depth--
		}
		start = t.kind == token.SEMICOLON
		p.next()
	}
	return decls, p
}

// isDecl tells `data Option` from a declaration in plain Go. There, a word
// at the start of a line can't be followed by one of these.
func (p *parser) isDecl() bool {
	k := p.toks[p.i+1].kind
	return k == token.IDENT || k == token.FUNC || k == token.TYPE || k == token.VAR || k == token.CONST
}

func (p *parser) decl(d *Decl) (end token.Pos) {
	p.receiver(d)
	d.NameTok = p.i
	d.Name += p.want(token.IDENT).lit
	// type Names []string and type Row [3]int have no type parameters.
	list := d.Kind == "type" && (p.toks[p.i+1].kind != token.IDENT || p.toks[p.i+2].kind == token.RBRACK)
	if d.Open = p.i; !list && p.got(token.LBRACK) {
		d.TParams = p.params(token.RBRACK)
		d.Close = p.i
	} else {
		d.Close = p.i
	}
	switch d.Kind {
	case "value":
		return p.value(d)
	case "type":
		if p.got(token.STRUCT) {
			return p.bundle(d)
		}
		// An alias, so that F[A] and what it means are the same type. For type
		// Offset int it's enough that Go tells them apart.
		if d.New = !p.got(token.ASSIGN); d.New && len(d.TParams) > 0 {
			p.want(token.ASSIGN)
		}
		d.Result = p.expr()
		end = p.toks[p.i-1].pos
		p.endDecl()
		return end
	case "data":
		return p.data(d)
	}
	p.want(token.LPAREN)
	d.Params = append(d.Params, p.params(token.RPAREN)...)
	d.variadic()
	if d.Kind == "checked" {
		p.results(d)
	} else {
		d.Result = p.typ()
	}
	at := p.peek().pos
	words := []string{"requires", "ensures", "preserves"}
	if d.Kind == "checked" {
		words = append(words, "settles", "finalizes", "decreases")
	}
	c := p.contract(words...)
	if f := c["finalizes"]; len(f) > 1 {
		fail(f[1].Pos(), "there's a finalizes already. Join them in one func with &&")
	} else if len(f) == 1 {
		if len(c["settles"]) == 0 {
			fail(f[0].Pos(), "finalizes says what has to be cleaned up, and it goes with a settles that says what there is before that")
		}
		d.Finalizes = f[0]
	}
	if s, n := c["settles"], c["decreases"]; len(s) > 0 && len(n) < 2 {
		if len(s) > 1 {
			fail(s[1].Pos(), "there's a settles already. Join them in one func with &&")
		}
		if d.Settles = s[0]; len(n) > 0 {
			d.Decreases = n[0]
		}
	} else if len(n) > 0 {
		fail(n[0].Pos(), "a func only has one decreases, and that goes with settles. For a loop, it comes after for")
	}
	if d.Proof && len(c) > 0 {
		fail(at, "requires and ensures belong on a pure func, a proof takes hypotheses as parameters")
	}
	d.Requires, d.Ensures = c["requires"], c["ensures"]
	d.Body = p.block()
	p.endDecl()
	return d.Body.End
}

// hasResult looks for a result type, where a contract or the body may come instead.
func (p *parser) hasResult() bool {
	t := p.peek()
	word := t.kind == token.IDENT && (t.lit == "requires" || t.lit == "ensures" || t.lit == "preserves" || t.lit == "settles" || t.lit == "finalizes")
	return !word && t.kind != token.LBRACE && t.kind != token.SEMICOLON
}

func (p *parser) endDecl() {
	if t := p.peek(); t.kind != token.EOF {
		p.want(token.SEMICOLON)
	}
}

func (p *parser) data(d *Decl) token.Pos {
	p.want(token.LBRACE)
	for p.peek().kind != token.RBRACE {
		t := p.want(token.IDENT)
		if p.cons[t.lit] != nil {
			fail(t.pos, "%s is already a constructor", t.lit)
		}
		con := &Con{At: t.pos, Name: t.lit, Tag: len(d.Cons)}
		p.want(token.LPAREN)
		con.Fields = p.params(token.RPAREN)
		for _, f := range con.Fields {
			con.Text = append(con.Text, f.Text)
		}
		if k := p.peek().kind; k != token.SEMICOLON && k != token.RBRACE {
			con.Path = p.expr()
		}
		d.Cons = append(d.Cons, con)
		p.cons[t.lit] = con
		if !p.got(token.SEMICOLON) {
			break
		}
	}
	end := p.want(token.RBRACE).pos
	p.endDecl()
	return end
}

// goText is the Go for a data type, all on one line. A value has a tag that
// says which constructor made it, and a pointer to that constructor's fields.
// Path constructors aren't there: when a program runs, no path is ever part way.
func (d *Decl) goText() string {
	var names []string
	for _, tp := range d.TParams {
		names = append(names, tp.Name)
	}
	params, args := "", ""
	if len(names) > 0 {
		args = "[" + strings.Join(names, ", ") + "]"
		params = "[" + strings.Join(names, ", ") + " any]"
	}
	typ := "type " + d.Name + params + " struct { tag int"
	var funcs string
	for _, c := range d.Cons {
		if c.Path != nil {
			continue
		}
		var fields, ps, vals []string
		for i, t := range c.Text {
			fields = append(fields, fmt.Sprintf("f%d %s", i, t))
			ps = append(ps, fmt.Sprintf("x%d %s", i, t))
			vals = append(vals, fmt.Sprintf("x%d", i))
		}
		box := "struct{ " + strings.Join(fields, "; ") + " }"
		value := fmt.Sprintf("tag: %d", c.Tag)
		if len(fields) > 0 {
			typ += fmt.Sprintf("; c%d *%s", c.Tag, box)
			value += fmt.Sprintf(", c%d: &%s{%s}", c.Tag, box, strings.Join(vals, ", "))
		}
		funcs += fmt.Sprintf("; func %s%s(%s) %s%s { return %s%s{%s} }",
			c.Name, params, strings.Join(ps, ", "), d.Name, args, d.Name, args, value)
	}
	return typ + " }" + funcs
}

// dataSwitch parses a switch on a data type. In Go it becomes a switch on the tag.
func (p *parser) dataSwitch() Stmt {
	s := &Switch{At: p.next().pos}
	put := func(from, to int, text string) { p.erase = append(p.erase, span{from, to, text}) }
	at := p.file.Offset(p.peek().pos)
	put(at, at, "cube := ")
	back := p.inside(true)
	s.X = p.expr()
	back()
	at = p.file.Offset(p.want(token.LBRACE).pos)
	put(at, at, "; cube.tag ")
	for p.peek().kind == token.CASE {
		start, mark := p.file.Offset(p.next().pos), len(p.erase)
		from := p.peek().pos
		id := p.want(token.IDENT)
		con := p.cons[id.lit]
		if con == nil {
			fail(id.pos, "%s isn't a constructor declared above", id.lit)
		}
		c := Case{Con: &Ident{At: id.pos, Name: id.lit}, Body: &Block{}}
		p.want(token.LPAREN)
		for p.peek().kind != token.RPAREN {
			t := p.want(token.IDENT)
			c.Names = append(c.Names, &Ident{At: t.pos, Name: t.lit})
			if !p.got(token.COMMA) {
				break
			}
		}
		p.want(token.RPAREN)
		if len(c.Names) != len(con.Fields) {
			fail(id.pos, "%s has %d fields, not %d", id.lit, len(con.Fields), len(c.Names))
		}
		if con.Path != nil {
			p.want(token.LPAREN)
			for p.peek().kind == token.IDENT {
				t := p.next()
				c.Dims = append(c.Dims, &Ident{At: t.pos, Name: t.lit})
				if !p.got(token.COMMA) {
					break
				}
			}
			p.want(token.RPAREN)
		}
		to := p.file.Offset(p.want(token.COLON).pos)
		put(p.file.Offset(from), to, fmt.Sprint(con.Tag))
		text := ""
		for i, n := range c.Names {
			if n.Name != "_" {
				text += fmt.Sprintf(" %s := cube.c%d.f%d; _ = %s;", n.Name, con.Tag, i, n.Name)
			}
		}
		put(to+1, to+1, text)
		for k := p.peek().kind; k != token.CASE && k != token.RBRACE; k = p.peek().kind {
			c.Body.List = flat(c.Body.List, p.stmt())
			if !p.got(token.SEMICOLON) {
				break
			}
		}
		c.Body.End = p.peek().pos
		if con.Path != nil { // this case never runs, so all of it goes
			p.erase = append(p.erase[:mark], span{start, p.file.Offset(c.Body.End), ""})
		}
		s.Cases = append(s.Cases, c)
	}
	at = p.file.Offset(p.want(token.RBRACE).pos)
	sep := ""
	if p.toks[p.i-2].kind != token.SEMICOLON {
		sep = "; " // only here: an empty statement confuses go test -cover
	}
	put(at, at, sep+`default: panic("unreachable") `)
	return s
}

// switchStmt parses a switch. One on ordinary values is Go as it is, and is checked as if
// it were written with if and else.
func (p *parser) switchStmt() Stmt {
	if s := p.typeSwitch(); s != nil {
		return s
	}
	start, erased := p.i, len(p.erase)
	at := p.next().pos
	back := p.inside(true)
	var init Stmt
	if p.assigns() {
		init = p.simple()
		p.want(token.SEMICOLON)
	}
	var x Expr
	if p.peek().kind != token.LBRACE {
		x = p.expr()
	}
	back()
	p.want(token.LBRACE)
	if init == nil && p.peek().kind == token.CASE && p.toks[p.i+1].kind == token.IDENT && p.toks[p.i+2].kind == token.LPAREN {
		p.i, p.erase = start, p.erase[:erased]
		return p.dataSwitch()
	}
	before := prefix(init)
	if x != nil && !steady(x) { // it's compared more than once
		name := &Ident{At: x.Pos(), Name: "·tag"}
		before = append(before, &Assign{At: x.Pos(), Define: true, Names: []*Ident{name}, Values: []Expr{x}})
		x = name
	}
	type branch struct {
		cond Expr // nil for default
		body []Stmt
		on   bool // it goes on with the next one
	}
	var all []branch
	hasDefault := false
	for p.peek().kind != token.RBRACE {
		var k branch
		if t := p.next(); t.kind == token.DEFAULT {
			if hasDefault {
				fail(t.pos, "there is a default already")
			}
			hasDefault = true
		} else if t.kind == token.CASE {
			for {
				y := p.expr()
				if x != nil {
					y = &Binary{y.Pos(), token.EQL, x, y}
				}
				if k.cond == nil {
					k.cond = y
				} else {
					k.cond = &Binary{y.Pos(), token.LOR, k.cond, y}
				}
				if !p.got(token.COMMA) {
					break
				}
			}
		} else {
			fail(t.pos, "expected case or default")
		}
		p.want(token.COLON)
		for t := p.peek(); t.kind != token.CASE && t.kind != token.DEFAULT && t.kind != token.RBRACE; t = p.peek() {
			if k.on {
				fail(t.pos, "fallthrough has to be the last statement of a case")
			}
			if t.kind == token.FALLTHROUGH {
				p.next()
				k.on = true
			} else {
				k.body = flat(k.body, p.stmt())
			}
			if !p.got(token.SEMICOLON) {
				break
			}
		}
		all = append(all, k)
	}
	end := p.next().pos
	for i := len(all) - 1; i >= 0; i-- {
		if all[i].on {
			if i == len(all)-1 {
				fail(end, "the last case can't fall through")
			}
			all[i].body = []Stmt{&Block{List: all[i].body, End: end}, &Block{List: all[i+1].body, End: end}}
		}
	}
	var rest []Stmt
	for _, k := range all {
		if k.cond == nil {
			rest = k.body
		}
	}
	breaks := false
	for i := len(all) - 1; i >= 0; i-- {
		breaks = breaks || leavesSwitch(all[i].body)
		if k := all[i]; k.cond != nil {
			rest = []Stmt{&If{At: at, Cond: k.cond, Then: &Block{List: k.body, End: end}, Else: rest}}
		}
	}
	b := &Block{List: append(before, rest...), End: end}
	if breaks {
		return &Breakable{Body: b}
	}
	return b
}

// steady reports whether e is a name, a field or a number: it gives the same each time.
func steady(e Expr) bool {
	switch e := e.(type) {
	case *Ident, *Num, *Lit, *Str:
		return true
	case *Sel:
		return steady(e.X)
	}
	return false
}

// flat adds s to list.
func flat(list []Stmt, s Stmt) []Stmt {
	if all, ok := s.(*Several); ok {
		return append(list, all.List...)
	}
	return append(list, s)
}

// leavesSwitch reports whether there is a break that belongs to the switch around list.
func leavesSwitch(list []Stmt) bool {
	for _, s := range list {
		found := false
		switch s := s.(type) {
		case *Jump:
			found = s.Go == token.BREAK && s.Label == ""
		case *Block:
			found = leavesSwitch(s.List)
		case *If:
			found = leavesSwitch(s.Then.List) || leavesSwitch(s.Else)
		case *Switch:
			for _, k := range s.Cases {
				found = found || leavesSwitch(k.Body.List)
			}
		}
		if found {
			return true
		}
	}
	return false
}

// inside sets header, and returns a func that puts it back.
func (p *parser) inside(header bool) func() {
	old, elem := p.header, p.elem
	p.header, p.elem = header, false
	return func() { p.header, p.elem = old, elem }
}

// elemType parses the T of []T, where a { doesn't belong to T.
func (p *parser) elemType() Expr {
	defer p.inside(true)()
	old := p.elem
	defer func() { p.elem = old }()
	p.elem = true
	return p.parse(true)
}

// assertion parses assert x > 0. A func of your own called assert still works.
func (p *parser) assertion() Stmt {
	t := p.peek()
	if t.kind != token.IDENT || t.lit != "assert" {
		return nil
	}
	switch p.toks[p.i+1].kind {
	case token.IDENT, token.INT, token.NOT, token.FLOAT, token.CHAR, token.STRING, token.MUL, token.SUB:
	default:
		return nil
	}
	p.next()
	x := p.expr()
	onlyDenied(x, false)
	p.erase = append(p.erase, span{from: p.file.Offset(t.pos), to: p.lastEnd()})
	return &Assert{t.pos, x}
}

// contract parses clauses such as `requires x > 0`, each starting with one of
// the given words. They are erased, together with the { that follows them. That
// { has to move up, because Go wants it on the line before the clauses.
func (p *parser) contract(words ...string) map[string][]Expr {
	defer p.inside(true)()
	found := map[string][]Expr{}
	from := p.file.Offset(p.peek().pos)
	for {
		at := p.i
		p.got(token.SEMICOLON)
		t := p.peek()
		if t.kind == token.IDENT && slices.Contains(words, t.lit) {
			p.next()
			e := p.expr()
			if t.lit != "until" {
				onlyDenied(e, t.lit == "ensures")
			}
			if t.lit == "preserves" { // true before, and true again after
				found["requires"] = append(found["requires"], e)
				found["ensures"] = append(found["ensures"], e)
			} else {
				found[t.lit] = append(found[t.lit], e)
			}
			continue
		}
		if len(found) > 0 && t.kind == token.LBRACE {
			p.erase = append(p.erase, span{from, p.file.Offset(t.pos) + 1, " {"})
		} else {
			p.i = at
		}
		return found
	}
}

func (p *parser) block() *Block {
	defer p.inside(false)()
	p.want(token.LBRACE)
	b := &Block{}
	for p.peek().kind != token.RBRACE {
		b.List = flat(b.List, p.stmt())
		if !p.got(token.SEMICOLON) {
			break
		}
	}
	b.End = p.want(token.RBRACE).pos
	return b
}

func (p *parser) stmt() Stmt {
	switch t := p.peek(); t.kind {
	case token.RETURN:
		p.next()
		if k := p.peek().kind; k == token.SEMICOLON || k == token.RBRACE {
			return &Return{At: t.pos}
		}
		x := p.expr()
		if p.peek().kind != token.COMMA {
			return &Return{t.pos, x}
		}
		list := []Expr{x}
		for p.got(token.COMMA) {
			list = append(list, p.expr())
		}
		return &Return{t.pos, &Tuple{list}}
	case token.BREAK, token.CONTINUE:
		p.next()
		j := &Jump{At: t.pos, Go: t.kind}
		if p.peek().kind == token.IDENT {
			j.Label = p.next().lit
		}
		return j
	case token.FALLTHROUGH:
		fail(t.pos, "fallthrough has to be the last statement of a case")
	case token.CONST:
		p.next()
		var all []Stmt
		for _, k := range p.constGroup(t.pos) {
			all = append(all, k)
		}
		return &Several{all}
	case token.VAR:
		p.next()
		return &Several{p.vars(t.pos)}
	case token.LBRACE:
		return p.block()
	case token.IDENT:
		if p.toks[p.i+1].kind == token.COLON {
			return p.labelled()
		}
	case token.IF:
		defer p.inside(true)()
		p.next()
		s := &If{At: t.pos}
		if p.assigns() {
			s.Init = p.simple()
			p.want(token.SEMICOLON)
		}
		s.Cond = p.expr()
		s.Then = p.block()
		if p.got(token.ELSE) {
			if p.peek().kind == token.IF {
				s.Else = []Stmt{p.stmt()}
			} else {
				s.Else = p.block().List
			}
		}
		return s
	case token.FOR:
		return p.loop("")
	case token.SWITCH:
		return p.switchStmt()
	case token.SELECT:
		return p.selectStmt()
	}
	if s := p.assertion(); s != nil {
		return s
	}
	if s := p.promise(); s != nil {
		return s
	}
	if !p.assigns() {
		return p.store()
	}
	return p.simple()
}

// store parses an assignment to something other than a variable, or a call.
func (p *parser) store() Stmt {
	t := p.peek()
	const expected = "expected return, if, for, switch, a call, or an assignment"
	switch t.kind {
	case token.GO:
		p.next()
		call, ok := p.expr().(*Call)
		if !ok {
			fail(t.pos, "go needs a call, as in go f(x)")
		}
		return &Go{t.pos, call}
	case token.DEFER:
		p.next()
		call, ok := p.expr().(*Call)
		if !ok {
			fail(t.pos, "defer needs a call, as in defer c.mu.Unlock()")
		}
		return &Defer{t.pos, call}
	case token.IDENT, token.MUL, token.LPAREN, token.ARROW:
	default:
		fail(t.pos, expected)
	}
	x := p.expr()
	op := p.peek()
	if op.kind == token.COMMA {
		return p.stores(x)
	}
	if p.got(token.ARROW) {
		return &Send{op.pos, x, p.expr(), false}
	}
	if !isAssign(op.kind) {
		switch x.(type) {
		case *Call, *Recv:
			return &Do{x}
		}
		fail(t.pos, expected)
	}
	placeable(x)
	p.next()
	return &Store{op.pos, x, p.assigned(op, x)}
}

// placeable makes sure that x is something to assign to.
func placeable(x Expr) {
	for y := x; ; {
		switch v := y.(type) {
		case *Sel:
			y = v.X
			continue
		case *Deref:
			y = v.X
			continue
		case *Ident:
		case *Call:
			if v.Bracket && len(v.Args) == 1 {
				y = v.Fn
				continue
			}
			fail(v.Pos(), "give this call a line of its own first")
		default:
			fail(y.Pos(), "this can't be assigned to")
		}
		return
	}
}

func isAssign(k token.Token) bool {
	return k == token.ASSIGN || k == token.INC || k == token.DEC || k >= token.ADD_ASSIGN && k <= token.AND_NOT_ASSIGN
}

// isInvariant tells for invariant x { from a loop with a condition that is called invariant.
func (p *parser) isInvariant() bool {
	if t := p.peek(); t.kind != token.IDENT || t.lit != "invariant" && t.lit != "until" && t.lit != "decreases" {
		return false
	}
	switch p.toks[p.i+1].kind {
	case token.IDENT, token.NOT, token.INT:
		return true
	}
	return false
}

func (p *parser) loop(label string) Stmt {
	defer p.inside(true)()
	s := &For{At: p.next().pos, Label: label}
	var over *Range
	if p.peek().kind == token.RANGE || p.assigns() && p.isRange() {
		over = &Range{Loop: s}
		if p.peek().kind != token.RANGE {
			names, _ := p.names()
			over.Key = names[0]
			if len(names) == 2 {
				over.Value = names[1]
			} else if len(names) > 2 {
				fail(names[2].At, "range gives at most two values")
			}
			if p.got(token.ASSIGN) {
				defer over.assigns()
			} else {
				p.want(token.DEFINE)
			}
		}
		p.next()
		over.Over = p.expr()
	} else if p.assigns() || p.peek().kind == token.SEMICOLON {
		if p.assigns() {
			s.Init = p.simple()
		}
		p.want(token.SEMICOLON)
		if p.peek().kind == token.SEMICOLON {
			s.Cond = &Ident{At: s.At, Name: "true"}
		} else {
			s.Cond = p.expr()
		}
		p.want(token.SEMICOLON)
		if p.assigns() {
			s.Post = p.simple()
		}
	} else if p.peek().kind == token.LBRACE || p.isInvariant() {
		s.Cond = &Ident{At: s.At, Name: "true"}
	} else {
		s.Cond = p.expr()
	}
	mark := len(p.erase)
	c := p.contract("invariant", "decreases", "until")
	s.Invariants = c["invariant"]
	if ds := c["decreases"]; len(ds) > 1 {
		fail(ds[1].Pos(), "a loop has only one decreases")
	} else if len(ds) == 1 {
		s.Decreases = ds[0]
	}
	if us := c["until"]; len(us) > 1 || len(us) == 1 && s.Decreases != nil {
		fail(us[len(us)-1].Pos(), "a loop has only one until or decreases")
	} else if len(us) == 1 {
		call, ok := us[0].(*Call)
		id := &Ident{}
		if ok {
			id, ok = call.Fn.(*Ident)
		}
		if !ok || id.Name != "ended" || call.Bracket || len(call.Args) != 1 {
			fail(us[0].Pos(), "write until ended(ctx), with what ends this loop")
		}
		s.Until = call.Args[0]
	}
	s.Finite = over != nil
	from := p.i
	if over != nil && len(c) == 0 {
		if all := p.oneByOne(over, label); all != nil {
			return all
		}
	}
	s.Body = p.block()
	if over != nil {
		if k := over.Key; k != nil && k.Name != "_" && len(c) > 0 {
			// If only the erased part used the key, Go would call it unused.
			uses := func(t tok) bool { return t.kind == token.IDENT && t.lit == k.Name }
			if !slices.ContainsFunc(p.toks[from:p.i], uses) {
				p.erase[mark].put += " _ = " + k.Name + ";"
			}
		}
		return over
	}
	return s
}

// oneByOne takes  for _, x := range []T{&a{}, &b{}} { ... }  as a block for each of them. They are
// different objects, and mostly of different types, so there's little to say about all of them at once.
// It returns nil for other loops.
func (p *parser) oneByOne(over *Range, label string) Stmt {
	lit, ok := over.Over.(*SliceLit)
	if !ok || lit.Array != nil || over.Value == nil || over.Value.Name == "_" || len(lit.Vals) == 0 || len(lit.Vals) > 8 || slices.ContainsFunc(lit.Keys, func(k Expr) bool { return k != nil }) {
		return nil
	}
	for _, v := range lit.Vals {
		a, ok := v.(*AddressOf)
		if !ok {
			return nil
		}
		if _, ok := a.X.(*StructLit); !ok {
			return nil
		}
	}
	at := over.Loop.At
	name := func(i int) *Ident { return &Ident{At: at, Name: "·each" + strconv.Itoa(i)} }
	all := &Block{}
	for i, v := range lit.Vals {
		all.List = append(all.List, &Assign{At: at, Define: true, Names: []*Ident{name(i)}, Values: []Expr{v}, Type: lit.Type.Elem})
	}
	from, erased := p.i, len(p.erase)
	for i := range lit.Vals {
		p.i = from
		p.erase = p.erase[:erased]
		body := p.block()
		// Here, continue leaves the block of this one, and break the one around all of them.
		leave(body.List, label, false, false)
		var first []Stmt
		if k := over.Key; k != nil && k.Name != "_" {
			first = append(first, &Assign{At: at, Define: true, Names: []*Ident{k}, Values: []Expr{&Num{At: at, N: int64(i)}}})
		}
		first = append(first, &Assign{At: at, Define: true, Names: []*Ident{over.Value}, Values: []Expr{name(i)}, Type: lit.Type.Elem})
		all.List = append(all.List, &Breakable{Body: &Block{List: append(first, body.List...), End: body.End}, Label: "·next"})
		all.End = body.End
	}
	return &Breakable{Body: all, Label: "·all"}
}

// leave renames the jumps of a loop for oneByOne. A break or continue without a label may belong to
// something else in there.
func leave(list []Stmt, label string, otherBreak, otherNext bool) {
	for _, s := range list {
		switch s := s.(type) {
		case *Jump:
			next := s.Go == token.CONTINUE
			if s.Label == "" && (next && otherNext || !next && otherBreak) || s.Label != "" && s.Label != label {
				continue
			}
			s.Label = "·all"
			if next {
				s.Go, s.Label = token.BREAK, "·next"
			}
		case *Block:
			leave(s.List, label, otherBreak, otherNext)
		case *Breakable:
			leave(s.Body.List, label, true, otherNext)
		case *If:
			leave(s.Then.List, label, otherBreak, otherNext)
			leave(s.Else, label, otherBreak, otherNext)
		case *For:
			leave(s.Body.List, label, true, true)
		case *Range:
			leave(s.Loop.Body.List, label, true, true)
		case *Switch:
			for _, k := range s.Cases {
				leave(k.Body.List, label, otherBreak, otherNext)
			}
		case *Select:
			for _, k := range s.Cases {
				leave(k.Body.List, label, true, otherNext)
			}
		}
	}
}

// names reads x, y, z and returns the token after them, without taking it.
func (p *parser) names() ([]*Ident, tok) {
	var ids []*Ident
	for {
		t := p.want(token.IDENT)
		ids = append(ids, &Ident{At: t.pos, Name: t.lit})
		if !p.got(token.COMMA) {
			return ids, p.peek()
		}
	}
}

// assigns reports whether a statement such as x := 1 or x++ comes next.
func (p *parser) assigns() bool {
	i := p.i
	for p.toks[i].kind == token.IDENT {
		i++
		if p.toks[i].kind != token.COMMA {
			break
		}
		i++
	}
	k := p.toks[i].kind
	return i > p.i && (k == token.DEFINE || isAssign(k))
}

func (p *parser) isRange() bool {
	i := p.i
	for p.toks[i].kind == token.IDENT || p.toks[i].kind == token.COMMA {
		i++
	}
	return (p.toks[i].kind == token.DEFINE || p.toks[i].kind == token.ASSIGN) && p.toks[i+1].kind == token.RANGE
}

func (p *parser) simple() Stmt {
	if t := p.peek(); !p.assigns() {
		fail(t.pos, "expected return, if, for, switch, or an assignment to a variable")
	}
	names, op := p.names()
	s := &Assign{At: op.pos, Define: op.kind == token.DEFINE, Names: names}
	p.next()
	if op.kind == token.DEFINE || op.kind == token.ASSIGN {
		for {
			s.Values = append(s.Values, p.expr())
			if !p.got(token.COMMA) {
				break
			}
		}
		_, call := s.Values[0].(*Call)
		_, recv := s.Values[0].(*Recv)
		_, isType := s.Values[0].(*TypeAssert)
		if len(s.Values) != len(names) && !((call || (recv || isType) && len(names) == 2) && len(s.Values) == 1) {
			fail(op.pos, "%d variables but %d values", len(names), len(s.Values))
		}
		return s
	}
	if len(names) != 1 {
		fail(op.pos, "%s changes one variable at a time", op.kind)
	}
	s.Values = []Expr{p.assigned(op, names[0])}
	return s
}

// assigned parses the rest of an assignment to x, and gives its new value.
// x += e means x = x + e, and x++ means x = x + 1.
func (p *parser) assigned(op tok, x Expr) Expr {
	var by Expr = &Num{op.pos, 1}
	kind := token.ADD
	switch op.kind {
	case token.ASSIGN:
		return p.expr()
	case token.INC:
	case token.DEC:
		kind = token.SUB
	default:
		kind = op.kind - token.ADD_ASSIGN + token.ADD
		by = p.expr()
	}
	return &Binary{op.pos, kind, x, by}
}

// params parses up to the closing bracket, with Go's grouping: in (f, g T, x U)
// both f and g have type T. If no entry has a name, all entries are types.
func (p *parser) params(end token.Token) []Param {
	defer p.inside(false)()
	if end == token.RBRACK { // there, any is the type of a type
		defer p.anyIsValue(false)()
	}
	type entry struct {
		first, typ Expr
		text       string // of typ, or of first if there is no typ
	}
	text := func(i int) string { // from token i up to here
		return string(p.src[p.file.Offset(p.toks[i].pos):p.file.Offset(p.peek().pos)])
	}
	var es []entry
	named := false
	for p.peek().kind != end {
		at := p.i
		var e entry
		if t := p.peek(); t.kind == token.IDENT && p.toks[p.i+1].kind == token.MUL {
			p.next()
			e.first = &Ident{At: t.pos, Name: t.lit} // p *T is a parameter, not a product
		} else {
			e.first = p.expr()
		}
		e.text = text(at)
		if k := p.peek().kind; k != token.COMMA && k != end {
			at = p.i
			e.typ = p.expr()
			e.text = text(at)
			named = true
		}
		es = append(es, e)
		if !p.got(token.COMMA) {
			break
		}
	}
	p.want(end)
	out := make([]Param, len(es))
	if !named {
		for i, e := range es {
			out[i] = Param{"_", e.first, e.text}
		}
		return out
	}
	var typ Expr
	var written string
	for i := len(es) - 1; i >= 0; i-- {
		if es[i].typ != nil {
			typ, written = es[i].typ, es[i].text
		}
		if c, ok := es[i].first.(*Call); ok && c.Bracket && typ != nil && blanks(c.Args) {
			// F[_] any is a type constructor: a func(any) any.
			if id, ok := c.Fn.(*Ident); ok {
				kind := &FuncType{At: id.At, Result: typ}
				for _, a := range c.Args {
					kind.Params = append(kind.Params, Param{Name: "_", Type: &Ident{At: a.Pos(), Name: "any"}})
				}
				out[i] = Param{id.Name, kind, written}
				continue
			}
		}
		first := es[i].first
		if typ != nil && es[i].typ != nil {
			for { // xs [2][3]int looks like xs[2][3], and then a type
				c, ok := first.(*Call)
				if !ok || !c.Bracket || len(c.Args) != 1 {
					break
				}
				typ, first = &ArrayType{At: c.Args[0].Pos() - 1, Len: c.Args[0], Elem: typ}, c.Fn
			}
			if es[i].first != first {
				at := p.file.Offset(first.Pos()) + len(first.(*Ident).Name)
				written = string(p.src[at:p.file.Offset(es[i].typ.Pos())]) + written
			}
		}
		id, ok := first.(*Ident)
		if !ok || typ == nil {
			fail(es[i].first.Pos(), "mixed named and unnamed parameters")
		}
		out[i] = Param{id.Name, typ, written}
	}
	return out
}

// funcResult parses what comes after the parameters of a func type.
func (p *parser) funcResult(open token.Pos) Expr {
	switch t := p.peek(); t.kind {
	case token.LPAREN: // one or several, or the start of a longer expression
		start := p.i
		p.next()
		var list []Param
		if try(func() { list = p.params(token.RPAREN) }) == nil && p.peek().kind.Precedence() == 0 && p.peek().kind != token.PERIOD {
			if len(list) == 1 && list[0].Name == "_" {
				return list[0].Type
			}
			return &Results{At: open, List: list}
		}
		p.i = start
	case token.LBRACE, token.SEMICOLON, token.COMMA, token.RPAREN, token.RBRACK, token.RBRACE, token.ASSIGN, token.STRING, token.EOF:
		return &Results{At: open}
	case token.IDENT:
		if !p.hasResult() {
			return &Results{At: open}
		}
	}
	return p.typ()
}

func blanks(es []Expr) bool {
	return !slices.ContainsFunc(es, func(e Expr) bool {
		id, ok := e.(*Ident)
		return !ok || id.Name != "_"
	})
}

// typ parses a type written directly before a body. As in Go, the { after
// func(A) B then opens that body, and does not make func(A) B a literal.
//
// A type can be an equation. func(x A) f(x) == g(x) says it for every x.
func (p *parser) typ() Expr  { return p.binary(token.EQL.Precedence(), true) }
func (p *parser) expr() Expr { return p.binary(1, false) }

func (p *parser) binary(prec int, isType bool) Expr {
	l := p.unary(isType)
	for {
		op := p.peek()
		if op.kind.Precedence() < prec {
			return l
		}
		p.next()
		l = &Binary{op.pos, op.kind, l, p.binary(op.kind.Precedence()+1, isType)}
	}
}

func (p *parser) unary(isType bool) Expr {
	if t := p.peek(); t.kind == token.NOT {
		p.next()
		return &Not{t.pos, p.unary(isType)}
	}
	return p.parse(isType)
}

func (p *parser) parse(isType bool) Expr {
	var e Expr
	switch t := p.next(); t.kind {
	case token.IDENT:
		e = &Ident{At: t.pos, Name: t.lit}
		if t.lit == "any" && p.anyValue {
			e = &Ident{At: t.pos, Name: anyName}
		}
	case token.INT, token.SUB:
		sign := ""
		if t.kind == token.SUB {
			if p.peek().kind != token.INT {
				return &Unary{t.pos, token.SUB, p.unary(isType)}
			}
			sign, t = "-", p.want(token.INT)
		}
		n, err := strconv.ParseInt(sign+t.lit, 0, 64)
		if err != nil {
			e = &Lit{t.pos, constant.MakeFromLiteral(t.lit, token.INT, 0), token.INT}
			if sign != "" {
				return &Unary{t.pos, token.SUB, e}
			}
			return e
		}
		e = &Num{t.pos, n}
	case token.ADD, token.XOR:
		return &Unary{t.pos, t.kind, p.unary(isType)}
	case token.FLOAT, token.CHAR, token.IMAG:
		return &Lit{t.pos, constant.MakeFromLiteral(t.lit, t.kind, 0), t.kind}
	case token.LBRACK:
		s := &Slice{At: t.pos}
		var array *ArrayType
		if !p.got(token.RBRACK) {
			array = &ArrayType{At: t.pos}
			if !p.got(token.ELLIPSIS) {
				back := p.inside(false)
				array.Len = p.expr()
				back()
			}
			p.want(token.RBRACK)
			array.Elem = p.elemType()
			if isType || p.peek().kind != token.LBRACE {
				return array
			}
			lit := p.elements(p.next().pos)
			return &SliceLit{Type: s, Array: array, Keys: lit.Keys, Vals: lit.Vals}
		}
		s.Elem = p.elemType()
		if !isType && p.peek().kind == token.LPAREN { // []byte(s)
			e = s
			break
		}
		if isType || p.peek().kind != token.LBRACE {
			return s
		}
		lit := p.elements(p.next().pos)
		return &SliceLit{Type: s, Keys: lit.Keys, Vals: lit.Vals}
	case token.MAP:
		p.want(token.LBRACK)
		back := p.inside(false)
		m := &MapType{At: t.pos, Key: p.expr()}
		back()
		p.want(token.RBRACK)
		m.Elem = p.elemType()
		if isType || p.peek().kind != token.LBRACE {
			return m
		}
		lit := p.elements(p.next().pos)
		if len(lit.Keys) != len(lit.Vals) || slices.Contains(lit.Keys, nil) {
			fail(lit.At, "a map needs a key before each value")
		}
		return &MapLit{Type: m, Keys: lit.Keys, Vals: lit.Vals}
	case token.CHAN:
		return p.chanType(t)
	case token.ARROW:
		if p.peek().kind == token.CHAN {
			return p.chanType(t)
		}
		return &Recv{At: t.pos, X: p.parse(false)}
	case token.STRUCT:
		if p.toks[p.i+1].kind != token.RBRACE {
			e = p.structType(t)
			break
		}
		p.want(token.LBRACE)
		p.want(token.RBRACE)
		if !isType && !p.header && p.got(token.LBRACE) {
			p.want(token.RBRACE)
			return &EmptyStruct{t.pos, true}
		}
		return &EmptyStruct{t.pos, false}
	case token.ELLIPSIS:
		return &Ellipsis{t.pos, p.parse(isType)}
	case token.STRING:
		e = &Str{t.pos, t.lit}
	case token.MUL:
		return &Deref{t.pos, p.parse(isType)}
	case token.AND:
		return &AddressOf{t.pos, p.parse(isType)}
	case token.LPAREN:
		back := p.inside(false)
		e = p.expr()
		back()
		p.want(token.RPAREN)
	case token.FUNC:
		ft := &FuncType{At: t.pos}
		if p.got(token.LBRACK) {
			ft.Params = p.params(token.RBRACK)
		}
		open := p.want(token.LPAREN).pos
		if len(ft.Params) == 0 && !isType && p.toks[p.i].kind == token.RPAREN && p.toks[p.i+1].kind == token.LBRACE {
			p.next()
			e = &Routine{t.pos, p.block()}
			break
		}
		ft.Params = append(ft.Params, p.params(token.RPAREN)...)
		ft.Result = p.funcResult(open)
		if isType || p.peek().kind != token.LBRACE {
			return ft
		}
		e = &FuncLit{ft, p.block()}
	case token.INTERFACE:
		if p.want(token.LBRACE); p.peek().kind != token.RBRACE {
			fail(t.pos, "give this interface a name first: pure type Name interface { ... }")
		}
		p.next()
		e = &Ident{At: t.pos, Name: anyName}
	default:
		fail(t.pos, "expected an expression, found %s", t.kind)
	}
	for {
		var end token.Token
		switch p.peek().kind {
		case token.PERIOD:
			p.next()
			if at := p.peek().pos; p.got(token.LPAREN) {
				a := &TypeAssert{X: e, At: at}
				if !p.got(token.TYPE) {
					back := p.inside(false)
					a.Type = p.typ()
					back()
				}
				p.want(token.RPAREN)
				e = a
				continue
			}
			f := p.want(token.IDENT)
			e = &Sel{e, f.pos, f.lit}
			continue
		case token.LBRACE:
			if p.header || !isName(e) || isType && !p.literal() {
				return e
			}
			e = p.structLit(e)
			continue
		case token.LPAREN:
			if id, ok := e.(*Ident); p.elem && ok && basic(id.Name) {
				return e
			}
			end = token.RPAREN
		case token.LBRACK:
			if p.toks[p.i+1].kind == token.RBRACK {
				return e // xs []int: the brackets start a type
			}
			end = token.RBRACK
		default:
			return e
		}
		at := p.next().pos
		back := p.inside(false)
		if end == token.RBRACK {
			if x := p.part(e, at); x != nil {
				back()
				e = x
				continue
			}
		}
		c := &Call{Fn: e, Bracket: end == token.RBRACK}
		for p.peek().kind != end {
			c.Args = append(c.Args, p.expr())
			c.Spread = p.got(token.ELLIPSIS)
			if !p.got(token.COMMA) {
				break
			}
		}
		back()
		c.End = p.want(end).pos
		e = c
	}
}

// isName reports whether e is Name, Name[...] or pkg.Name, which a struct literal
// starts with.
func isName(e Expr) bool {
	if c, ok := e.(*Call); ok && c.Bracket {
		e = c.Fn
	}
	if s, ok := e.(*Sel); ok {
		e = s.X
	}
	_, ok := e.(*Ident)
	return ok
}

// literal looks ahead, to tell the { of a struct literal from that of a body, as
// in proof P(p Point) Point{p.X, p.Y} == p { ... }. Nothing of the kind can
// follow a body.
func (p *parser) literal() bool {
	if p.toks[p.i+1].kind.IsKeyword() {
		return false
	}
	depth := 0
	for _, t := range p.toks[p.i:] {
		if depth == 0 && t.pos > p.peek().pos {
			return t.kind == token.EQL || t.kind == token.PERIOD || t.kind == token.LBRACE
		}
		switch t.kind {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			depth--
		}
	}
	return false
}

func (p *parser) structLit(typ Expr) Expr {
	open := p.want(token.LBRACE).pos
	lit := p.elements(open)
	s := &StructLit{Type: typ, Values: lit.Vals, End: lit.End}
	for _, k := range lit.Keys {
		id, ok := k.(*Ident)
		if k == nil {
			fail(open, "name all of the fields here, or none")
		} else if !ok {
			s.Names, s.Keys = nil, lit.Keys
			break
		}
		s.Names = append(s.Names, id)
	}
	return s
}

// labelled parses name: for ...
func (p *parser) labelled() Stmt {
	t := p.next()
	p.next()
	for p.got(token.SEMICOLON) {
	}
	switch p.peek().kind {
	case token.FOR:
		return p.loop(t.lit)
	case token.SWITCH, token.SELECT:
		s := p.stmt()
		if b, ok := s.(*Breakable); ok {
			s = b.Body
			b.Label = t.lit
			return &Breakable{Body: &Block{List: []Stmt{&Breakable{Body: b.Body}}, End: b.Body.End}, Label: t.lit}
		}
		return &Breakable{Body: &Block{List: []Stmt{s}, End: p.toks[p.i-1].pos}, Label: t.lit}
	}
	fail(t.pos, "a label only works on a for, a switch or a select here")
	return nil
}

// vars parses what comes after var in a func.
func (p *parser) vars(at token.Pos) (out []Stmt) {
	spec := func() {
		ids, op := p.names()
		var typ Expr
		if op.kind != token.ASSIGN {
			typ = p.typ()
		}
		if !p.got(token.ASSIGN) {
			for _, id := range ids {
				out = append(out, &Var{at, id, typ, nil, false})
			}
			return
		}
		s := &Assign{At: at, Define: true, Names: ids, Type: typ}
		for {
			s.Values = append(s.Values, p.expr())
			if !p.got(token.COMMA) {
				break
			}
		}
		if n := len(s.Values); n != len(ids) && n != 1 {
			fail(at, "%d variables but %d values", len(ids), n)
		}
		out = append(out, s)
	}
	if !p.got(token.LPAREN) {
		spec()
		return out
	}
	defer p.inside(false)()
	for p.peek().kind != token.RPAREN {
		if spec(); !p.got(token.SEMICOLON) {
			break
		}
	}
	p.want(token.RPAREN)
	return out
}

// assigns turns for i = range xs into for ·i := range xs { i = ·i; ... }.
func (s *Range) assigns() {
	for _, id := range []**Ident{&s.Key, &s.Value} {
		if x := *id; x != nil && x.Name != "_" {
			*id = &Ident{At: x.At, Name: "·" + x.Name}
			set := &Assign{At: x.At, Names: []*Ident{x}, Values: []Expr{*id}}
			s.Loop.Body = &Block{List: append([]Stmt{set}, s.Loop.Body.List...), End: s.Loop.Body.End}
		}
	}
}

// stores parses a.X, b = v, w, after its first place. Go works out all of the values
// before it assigns to any of the places. If that could make a difference, the values get
// names of their own first.
func (p *parser) stores(first Expr) Stmt {
	places := []Expr{first}
	for p.got(token.COMMA) {
		places = append(places, p.expr())
	}
	at := p.want(token.ASSIGN).pos
	var values []Expr
	for {
		values = append(values, p.expr())
		if !p.got(token.COMMA) {
			break
		}
	}
	for _, x := range places {
		placeable(x)
	}
	if len(values) != len(places) && len(values) != 1 {
		fail(at, "%d variables but %d values", len(places), len(values))
	}
	out := &Several{}
	name := func(i int) *Ident { return &Ident{At: places[i].Pos(), Name: fmt.Sprintf("·%d·%d", at, i)} }
	written := map[string]bool{}
	mixed, moves := false, false
	for i, x := range places {
		if i < len(values) && dependsOn(values[i], written) {
			mixed = true
		}
		moves = moves || placeDependsOn(x, written)
		noteWrite(x, written)
	}
	if moves {
		fail(at, "which places this assigns to depends on the assignment itself. Give each its own line")
	}
	if len(values) != len(places) {
		all := &Assign{At: at, Define: true, Values: values}
		for i := range places {
			all.Names = append(all.Names, name(i))
		}
		values = nil
		for i := range places {
			values = append(values, all.Names[i])
		}
		out.List = append(out.List, all)
	} else if mixed {
		for i, v := range values {
			switch v.(type) {
			case *Num, *Lit, *Str:
				continue
			}
			out.List = append(out.List, &Assign{At: at, Define: true, Names: []*Ident{name(i)}, Values: []Expr{v}})
			values[i] = name(i)
		}
	}
	for i, x := range places {
		if id, ok := x.(*Ident); ok {
			out.List = append(out.List, &Assign{At: at, Names: []*Ident{id}, Values: []Expr{values[i]}})
		} else {
			out.List = append(out.List, &Store{at, x, values[i]})
		}
	}
	return out
}

// noteWrite adds what changes when x is assigned to: a variable, the inside of one, a
// field of anything, or the elements of something.
func noteWrite(x Expr, written map[string]bool) {
	switch v := x.(type) {
	case *Ident:
		written["whole "+v.Name] = true
		return
	case *Sel:
		written["."+v.Name] = true
		x = v.X
	case *Call:
		written["[]"] = true
		x = v.Fn
	case *Deref:
		written["*"] = true
		return
	}
	for {
		switch v := x.(type) {
		case *Sel:
			x = v.X
			continue
		case *Call:
			x = v.Fn
			continue
		case *Ident:
			written["inside "+v.Name] = true
		}
		return
	}
}

func dependsOn(e Expr, written map[string]bool) (yes bool) {
	if len(written) == 0 {
		return false
	}
	var walk func(n any)
	walk = func(n any) {
		switch v := n.(type) {
		case *Ident:
			yes = yes || written["whole "+v.Name] || written["inside "+v.Name]
			return
		case *Sel, *Deref:
			s, ok := v.(*Sel)
			yes = yes || written["*"] || ok && written["."+s.Name]
			if ok {
				if id, ok := s.X.(*Ident); ok {
					yes = yes || written["whole "+id.Name]
					return
				}
			}
		case *Call:
			if !v.Bracket {
				yes = true
			}
			yes = yes || written["[]"]
		}
		children(n, walk)
	}
	walk(e)
	return yes
}

// placeDependsOn is dependsOn for finding a place, and not for what is there.
func placeDependsOn(x Expr, written map[string]bool) bool {
	switch v := x.(type) {
	case *Sel:
		x = v.X
	case *Deref:
		x = v.X
	case *Call:
		if dependsOn(v.Args[0], written) {
			return true
		}
		x = v.Fn
	default:
		return false
	}
	if id, ok := x.(*Ident); ok {
		return written["whole "+id.Name]
	}
	return dependsOn(x, written)
}

// part parses the rest of x[i:j], if it's that.
func (p *parser) part(x Expr, at token.Pos) Expr {
	depth := 0
	for _, t := range p.toks[p.i:] {
		switch t.kind {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACE:
			depth--
		case token.RBRACK:
			if depth--; depth < 0 {
				return nil
			}
		case token.EOF, token.COMMA:
			if depth == 0 {
				return nil
			}
		}
		if t.kind == token.COLON && depth == 0 {
			return p.partOf(x, at)
		}
	}
	return nil
}

func (p *parser) partOf(x Expr, at token.Pos) Expr {
	e := &Part{X: x, At: at}
	if p.peek().kind != token.COLON {
		e.From = p.expr()
	}
	p.want(token.COLON)
	if k := p.peek().kind; k != token.RBRACK && k != token.COLON {
		e.To = p.expr()
	}
	if p.got(token.COLON) {
		e.Max = p.expr()
	}
	p.want(token.RBRACK)
	return e
}
