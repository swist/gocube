package main

// check.go: a bidirectional type checker. check pushes a known type inwards;
// infer works a type out. Both return the elaborated Term.

import (
	"fmt"
	"go/constant"
	"go/token"
	"maps"
	"slices"
	"strconv"
	"strings"
)

type Local struct {
	Name string
	Type Value
	// Assigning to a variable adds a new Local with the same ID, so the last
	// one is current. An ID is the index at which the variable was declared.
	ID     int
	Hidden bool // its block has ended
	// What it is, if it's a type parameter that Go doesn't have. See hkt.go.
	Kind kind

	// For slices that change, see slices.go.
	At      token.Pos // where it was declared
	New     bool      // it was made here
	Borrow  string    // reads or owns, if a contract says so
	Entry   Value     // its value at first, for old
	Group   int       // the number of a WaitGroup
	Result  bool      // a result with a name, which a plain return gives to the caller
	Const   *known    // what it is, if it's a constant
	Closure *closure  // it's a name for a few lines, see closures.go
	Impure  bool      // it's a func that may give another answer each time
	View    *alias    // it's another name for a part of something, see views.go
}

type Global struct {
	Type, Val Value
	Proof     bool
	Arity     int    // how many arguments a full call takes
	Requires  []Term // conditions on those arguments
	Ensures   []Term // conditions on those arguments and the result
	Kinds     []kind // of the type parameters
	Decl      *Decl
	Con       *DataCon // if this is a constructor
	Data      *Data    // if this is a data type
}

// builtin names can be shadowed by a parameter, but not by a declaration.
var builtin = map[string]bool{
	"any": true, "Interval": true, "Path": true, "Transport": true, "CloseBox": true, "When": true, "PathFromConversion": true, "ByArithmetic": true, "ByLogic": true, "SameByLogic": true, "SumFields": true,
	"int": true, "bool": true, "string": true, "byte": true, "error": true, "append": true, "copy": true, "cap": true, "make": true, "panic": true,
	"true": true, "false": true, "nil": true, "len": true, "Build": true, "delete": true, "close": true,
	"uint": true, "int8": true, "int16": true, "int32": true, "uint8": true, "uint16": true, "uint32": true, "int64": true, "uint64": true,
	"rune": true, "float32": true, "float64": true, "complex64": true, "complex128": true, "iota": true,
}

type Checker struct {
	File           *token.File // for messages that mention another line
	Globals        map[string]*Global
	Templates      map[string]*template
	ForAll         map[string]bool   // trusted types that anybody may use at any time
	Paths          map[string]string // what each package in the file is, see gotypes.go
	Dir            string            // where the go command has to run
	Files          *token.FileSet
	Bundles        map[string]*Bundle
	Build          bool                         // Build is used in code that is kept
	Missing        map[token.Pos]string         // type arguments that were left out, see infer.go
	Boxes          map[*Ident]*boxVar           // variables that may need a box, see box.go
	PointerMethods map[string]bool              // the names of all methods that want a pointer
	Given          map[token.Pos]token.Pos      // where a slice in a variable went to a struct, by declaration
	Impure         token.Pos                    // where a func that isn't pure, but could look like it, was put away
	PureCall       token.Pos                    // where a pure func or a contract calls a func in a field
	InBrackets     map[string]bool              // types of parameters in [ ]
	Deep           map[string]bool              // fields with slices of which something writes to the inner ones
	LooksAt        map[param]bool               // see looksAt
	Viewed         map[Expr]bool                // where a view is made, which gives nobody a value
	Taken          map[string]bool              // names that other files of the package declare
	Sync           bool                         // sync.WaitGroup is used
	In             token.Pos                    // the func whose body is checked
	Copied         int                          // how many variables were copied for its calls, which grows with the cases
	Cells          int                          // to number the memory that funcs hold
	Axioms         []Fact                       // what is trusted about variables, see trusted.go
	Grows          map[string]bool              // the names of fields that are appended to, or that hold a map that is written to
	Replaced       map[string]bool              // the names of fields that are assigned to
	Touched        map[string]bool              // and of those where a part is, or that something points to
	Answers        map[asked][]Fact             // what was proved or not before
	Logs           map[string]*funcLog          // who waits for what, see hangs.go
	Enders         map[string]bool              // the trusted types whose values may end, see cancel.go
	Conversions    map[token.Pos]conversionText // each Transport in code that is kept, see convert.go
	Bodies         []func()                     // the bodies of checked funcs, which may use each other
	Consts         map[string]*constDecl

	// For interfaces, see interfaces.go.
	Ifaces    map[string]*Iface
	Roomy     map[string]bool      // channels that surely have room for all, see classicgo.go
	Promised  map[*FuncLit][]Expr  // see keepsOf
	Methods   map[Stmt][]Stmt      // what goes before a statement with x.M in it
	Lists     [][][]given          // see newList
	Embeds    bool                 // some struct has an embedded field
	InIfaces  []Value              // the types of what is in some interface
	AskedFor  []Value              // the interfaces that one is asked for, as in x.(Stringer)
	AskedAt   map[string]token.Pos // and where
	Fulfilled map[string]bool      // which types keep the contracts of which interfaces
	Printed   token.Pos            // where an interface is printed
	Compares  map[string]token.Pos // where two interfaces of this type are compared
	Vars      map[string]bool      // the variables that never change, see vars.go
	Frozen    []cell               // and what they point to
	Ghosts    []string             // those of them that only exist in proofs, see ghosts.go
	Hides     map[string]hiding    // the methods that an interface doesn't say use one of them
	Quiet     map[string]token.Pos // where such a method may be called, by its short name
	Through   bool                 // this is in throughIface
	Changing  []global             // the variables that do change, see globals.go
	Everybody []share              // and those that everybody may lock
	Decls     []*Decl              // all of them
}

type Ctx struct {
	First bool // nothing of this expression ran yet, so a call may change memory, see hoist
	*Checker
	Locals []Local
	Env    Env
	Facts  []Fact // conditions known to be true or false here
	Pure   bool   // inside a pure func: proof-only syntax is not allowed

	// Learned holds what the functions called so far ensure.
	Learned *[]Fact

	Peek bool  // infer may give something borrowed, see slices.go
	Need Value // what infer should give, if that is known: only a hint

	// For checking statements; see stmts.go.
	Body            *Block
	Scope           int // where the current block's Locals begin
	Return          func(Ctx, Expr) Term
	Want            Value // the type to return
	Rec             *Rec  // set where recursive calls are allowed
	Self            *Self
	Refined         []refined // in a case of a switch: which value the variable has, see data.go
	Break, Continue func(Ctx) Term
	Labels          []label
	InConst         bool            // working out a constant
	Iota            int64           // which one it is in its group
	Assigned        map[string]bool // variables that change somewhere: false if only a field does
	Literal         int             // where the innermost func literal's Locals begin
	Erased          bool            // in the body of a trusted func, which may look at what only proofs see
	Inlined         int             // how many trusted funcs with a body this is in

	Memory // see owns.go
}

func (ck *Checker) newCtx(d *Decl) Ctx {
	fuel = 100000
	c := Ctx{Checker: ck, Pure: !d.Proof, Learned: new([]Fact), Assigned: map[string]bool{}, Facts: ck.Axioms}
	if d.Body != nil {
		c.note(d.Body.List, append(d.Params[:len(d.Params):len(d.Params)], d.Results...))
	}
	return c
}

// note adds the variables that these statements assign to.
func (c Ctx) note(list []Stmt, params []Param) {
	var names []string
	for _, p := range params {
		names = append(names, p.Name)
	}
	for _, id := range c.assigned(list, names...) {
		c.Assigned[id.Name] = c.Assigned[id.Name] || !id.Inside
	}
}

func (c Ctx) level() int { return len(c.Env) }

func (c Ctx) fresh(name string) VVar { return VVar{c.level(), name} }

func (c Ctx) bind(name string, typ Value) Ctx {
	n := len(c.Env)
	x := c.fresh(name)
	c.Locals = append(c.Locals[:n:n], Local{Name: name, Type: typ, ID: n})
	c.Env = append(c.Env[:n:n], x)
	if r := inRange(typ, x); r != nil {
		c = c.assume(r, true)
	}
	return c
}

// ---- Declarations

func (ck *Checker) decl(d *Decl) {
	if d.Template {
		return
	}
	if ck.Globals[d.Name] != nil {
		fail(d.At, "%s is already declared", d.Name)
	}
	onlyTrusted(d)
	onlyInProofs(d)
	switch d.Kind {
	case "data":
		ck.data(d)
		return
	case "trusted":
		if d.Sort != "func" {
			ck.trust(d)
			return
		}
	case "type":
		ck.alias(d)
		return
	case "var":
		ck.variable(d)
		return
	case "bundle", "value":
		if d.Kind == "value" && d.X != nil {
			x := d.Result
			if f, ok := x.(*Call); ok {
				x = f.Fn
			}
			if id, ok := x.(*Ident); !ok || ck.Bundles[id.Name] == nil {
				d.Kind, d.Result = "var", nil
				ck.variable(d)
				return
			}
		}
		if d.Kind == "bundle" && ck.plain(d) {
			d.Kind = "struct"
			ck.structure(d)
			return
		}
		ck.bundle(d)
		return
	}
	if d.Name == "_" || builtin[d.Name] {
		fail(d.At, "%s can't be used as a declaration's name", d.Name)
	}
	// func F[A any](x A) B { return e } is one curried function whose first
	// arguments happen to be types.
	d.fixElems()
	c := ck.newCtx(d)
	if g := ck.Globals[strings.TrimSuffix(d.Name, "."+shortName(d.Name))]; d.Method && g != nil && g.Decl != nil && len(g.Decl.TParams) == len(d.TParams) {
		d.TParams = append([]Param(nil), d.TParams...)
		for i, p := range g.Decl.TParams {
			d.TParams[i].Type = p.Type // [T comparable] is only written there
		}
	}
	all := append(append([]Param(nil), d.TParams...), d.Params...)
	doms := make([]Term, len(all))
	var kinds []kind
	for i, p := range all {
		if i < len(d.TParams) {
			var k kind
			doms[i], k = c.typeParam(p)
			kinds = append(kinds, k)
		} else {
			doms[i], _ = c.domain(p.Type)
			if c.Pure && c.isBundle(eval(c.Env, doms[i])) {
				fail(p.Type.Pos(), "a bundle exists only at compile time, so %s must be a parameter in [ ]", p.Name)
			}
		}
		c.noShadow(p.Name, p.Type.Pos())
		c = c.bind(p.Name, eval(c.Env, doms[i]))
		if i < len(kinds) {
			c.Locals[i].Kind = kinds[i]
		}
	}
	c.settle(doms, kinds)
	if d.Kind == "checked" || d.Kind == "trusted" && !d.Pure {
		ck.checked(d, c, doms, kinds)
		return
	}
	typ, _ := c.typ(d.Result)
	result := eval(c.Env, typ)

	// Inside the function, what it requires is known to be true.
	g := &Global{Proof: d.Proof, Arity: len(all), Kinds: kinds, Decl: d}
	spec := c
	spec.Spec = true // a contract is erased, so it may say more than Go can
	for _, r := range d.Requires {
		spec.Facts = c.Facts
		t := spec.check(r, vBool)
		g.Requires = append(g.Requires, t)
		c = c.assume(eval(c.Env, t), true)
	}
	for _, e := range d.Ensures {
		if c.lookup("result") >= 0 {
			fail(e.Pos(), "a parameter is called result, so ensures can't tell them apart")
		}
		in := c.bind("result", result)
		in.Spec = true
		for _, t := range g.Ensures {
			in = in.assume(eval(in.Env, t), true)
		}
		g.Ensures = append(g.Ensures, in.check(e, vBool))
	}
	if d.Kind == "trusted" {
		for i := len(all) - 1; i >= 0; i-- {
			typ = TPi{all[i].Name, doms[i], typ}
		}
		g.Type, g.Val = eval(nil, typ), answer(d.Name, len(all), nil)
		ck.Globals[d.Name] = g
		return
	}
	// At every return, what it ensures must hold with result set to that value.
	// The parameters in it are the ones the caller passed in.
	params := c.Env
	self := typ
	for i := len(all) - 1; i >= 0; i-- {
		self = TPi{all[i].Name, doms[i], self}
	}
	c.Self = &Self{d.Name, eval(nil, self), len(all), len(d.Requires) > 0, len(d.TParams), g}
	body := c.body(d.Body, result, func(c Ctx, e Expr) Term {
		t := c.check(e, c.Want)
		env := append(params[:len(params):len(params)], eval(c.Env, t))
		for _, en := range g.Ensures {
			c.mustProve(e.Pos(), "what is ensured of this result", eval(env, en))
		}
		return t
	})

	for i := len(all) - 1; i >= 0; i-- {
		typ = TPi{all[i].Name, doms[i], typ}
		body = TLam{all[i].Name, body}
	}
	g.Type, g.Val = eval(nil, typ), eval(nil, body)
	// The name is added only now, so a body can't call itself. Without that
	// rule, `return P(x)` would prove anything.
	ck.Globals[d.Name] = g
}

// ---- Types

// typ checks that e is a type and returns its universe level.
func (c Ctx) typ(e Expr) (Term, int) {
	if b, ok := e.(*Binary); ok && b.Op == token.EQL {
		return c.equation(b.At, b.L, b.R)
	}
	t, ty := c.infer(e)
	u, ok := ty.(VUniv)
	if !ok {
		fail(e.Pos(), "expected a type, but this has type %s", c.show(ty))
	}
	c.noMutex(e.Pos(), eval(c.Env, t))
	return t, u.Level
}

// telescope elaborates func(params) result into nested Pi types.
func (c Ctx) telescope(ps []Param, result Expr) (Term, int) {
	if len(ps) == 0 {
		return c.typ(result)
	}
	dom, l1 := c.domain(ps[0].Type)
	cod, l2 := c.bind(ps[0].Name, eval(c.Env, dom)).telescope(ps[1:], result)
	return TPi{ps[0].Name, dom, cod}, max(l1, l2)
}

// domain is typ, except that Interval is allowed too. It is not an ordinary type: you
// can take a dimension as a parameter, but not return one or compare two.
func (c Ctx) domain(e Expr) (Term, int) {
	if b := boundOf(e); b != "" {
		return TUniv{Bound: b}, 1
	}
	if id, ok := e.(*Ident); ok && c.lookup(id.Name) < 0 {
		if id.Name == "Interval" && !c.Pure {
			return TInterval{}, 0
		}
	}
	return c.typ(e)
}

// ---- Checking against a known type

func (c Ctx) check(e Expr, want Value) Term {
	if k, ok := c.isConst(e); ok && !isIface(want) {
		if _, isType := want.(VUniv); !isType {
			return c.converted(e, k, want).term()
		}
	}
	if isIface(want) && !isIdent(e, "nil") {
		c.Need = nil
		t, got := c.infer(e)
		return c.fitTo(e, t, got, want)
	}
	if f, ok := e.(*FuncLit); ok {
		return c.checkFunc(f.Type.Params, f.Type.Result, f.Body, want, f.Pos())
	}
	if t, ok := c.construct(e, want); ok {
		return t
	}
	if n, ok := e.(*Num); ok {
		if _, ok := want.(VInterval); ok {
			if n.N != 0 && n.N != 1 {
				fail(e.Pos(), "the interval's only known points are 0 and 1")
			}
			return TEnd{n.N == 1}
		}
		if isNum(want) {
			literalFits(n, want)
			return TLit{n.N}
		}
		if isFloat(want) || isComplex(want) {
			k, _ := c.constant(n)
			return c.converted(n, k, want).term()
		}
	}
	if b, ok := e.(*Binary); ok && isNum(want) && c.flexible(e) { // 1 << n takes the type that is needed
		return c.shift(b, want)
	}
	if id, ok := e.(*Ident); ok && id.Name == "nil" && c.lookup("nil") < 0 && lends(want) {
		return c.quote(c.zero(want))
	}
	if id, ok := e.(*Ident); ok && id.Name == "nil" && c.lookup("nil") < 0 && isNilable(want) {
		if isFunc(want) {
			c.hasImpure(id.At)
		}
		return c.quote(null(want))
	}
	if u, ok := want.(VUniv); ok {
		// Where a type is needed, x == y is one: that of the paths from x to y.
		if b, ok := e.(*Binary); ok && b.Op == token.EQL {
			t, l := c.equation(b.At, b.L, b.R)
			c.fits(e, VUniv{Level: l}, u)
			return t
		}
	}
	c.Need = want
	in := c
	if _, ok := e.(*Ident); ok && isChan(want) && !receivable(want) {
		in.Named = true // nobody can receive from it there
	}
	t, got := in.infer(e)
	c.Need = nil
	t, got = c.instantiate(e, t, got, want)
	if u, ok := want.(VUniv); ok {
		c.noMutex(e.Pos(), eval(c.Env, t))
		c.fulfilsBound(e.Pos(), eval(c.Env, t), u.Bound)
	}
	if isFixed(got) || isFixed(want) {
		return c.fitTo(e, t, got, want)
	}
	if t := c.byLogicToo(t, got, want); t != nil {
		return t
	}
	c.fits(e, got, want)
	return t
}

func (c Ctx) checkFunc(ps []Param, result Expr, body *Block, want Value, at token.Pos) Term {
	if len(ps) == 0 {
		// The written result type must agree with the type we are checking against.
		r, _ := c.typ(result)
		if rv := eval(c.Env, r); !equal(c.level(), rv, want) {
			fail(result.Pos(), "result type mismatch\n    have  %s\n    want  %s", c.show(rv), c.show(want))
		}
		c.Literal = c.level()
		c.Body = body
		c.Memory = Memory{Later: c.Owner || c.Later, Ends: c.ends()} // by the time it runs, the memory may be different
		c.Assigned = maps.Clone(c.Assigned)
		var params []Param // some of these belong to the code around it, which does no harm
		for _, l := range c.Locals {
			params = append(params, Param{Name: l.Name})
		}
		c.note(body.List, params)
		return c.body(body, want, func(c Ctx, e Expr) Term { return c.check(e, c.Want) })
	}
	p := ps[0]
	d, _ := c.domain(p.Type)
	dom := eval(c.Env, d)
	c.noShadow(p.Name, p.Type.Pos())
	inner := c.bind(p.Name, dom)
	x := inner.Env[c.level()]

	switch want := want.(type) {
	case VPi:
		if !equal(c.level(), dom, want.Dom) {
			fail(p.Type.Pos(), "parameter type mismatch\n    have  %s\n    want  %s", c.show(dom), c.show(want.Dom))
		}
		return TLam{p.Name, inner.checkFunc(ps[1:], result, body, want.Cod(x), at)}

	case VPath:
		// THE cubical rule. A path from L to R is a function of i:
		// it must stay in the type everywhere ...
		if _, ok := dom.(VInterval); !ok {
			fail(p.Type.Pos(), "a path is a function of a dimension: write func(%s Interval)", p.Name)
		}
		t := inner.checkFunc(ps[1:], result, body, want.Type, at)
		// ... and be exactly L at 0 and R at 1.
		for _, end := range []struct {
			name string
			dim  Value
			want Value
		}{{"0", VEnd{false}, want.L}, {"1", VEnd{true}, want.R}} {
			got := eval(append(c.Env[:c.level():c.level()], end.dim), t)
			if !equal(c.level(), got, end.want) {
				fail(at, "this path ends in the wrong place at %s = %s\n    have  %s\n    want  %s",
					p.Name, end.name, c.show(got), c.show(end.want))
			}
		}
		return TLam{p.Name, t}
	}
	fail(at, "found a func, but %s is needed here", c.show(want))
	return nil
}

// ---- Inferring a type

func (c Ctx) lookup(name string) int {
	if name != "_" {
		for i := len(c.Locals) - 1; i >= 0; i-- {
			if c.Locals[i].Name == name && !c.Locals[i].Hidden {
				return i
			}
		}
	}
	return -1
}

func (c Ctx) inferExpr(e Expr) (Term, Value) {
	need := c.Need
	c.Need = nil
	if k, ok := c.isConst(e); ok {
		return k.term(), k.typed()
	}
	switch e := e.(type) {
	case *Ident:
		if i := c.lookup(e.Name); i >= 0 {
			whole, changes := c.Assigned[e.Name]
			if i < c.Literal && changes && (whole || !isPointer(c.Locals[i].Type)) {
				// Go's closures see later assignments, and ours wouldn't.
				fail(e.At, "%s changes, so a func literal can't use it (copy it to a new variable first)", e.Name)
			}
			if c.Pure && c.Locals[i].Kind == kindLaw {
				fail(e.At, "%s is a proof, and proofs are erased, so a pure func can't use it", e.Name)
			}
			if isGroup(c.Locals[i].Type) {
				fail(e.At, "a WaitGroup can't be copied or passed on yet: only %s.Go(func() { ... }) and %s.Wait() work", e.Name, e.Name)
			}
			if equal(c.level(), c.Locals[i].Type, noValue) {
				fail(e.At, "%s isn't a value that somebody sent if the channel was closed, and its type doesn't allow a zero value. So look at ok first", e.Name)
			}
			if isMutex(c.Locals[i].Type) {
				fail(e.At, "a mutex isn't a value, so it can't be used here")
			}
			if v := c.Locals[i].View; v != nil {
				if v.ptr != nil && !c.Looks && !c.Spec {
					fail(e.At, "%s is a part of the slice in %s, so it can't be kept or passed on as a value. Copy it first", e.Name, v.name)
				}
				return c.quote(c.viewed(e.At, v)), c.Locals[i].Type
			}
			c.leaks(e, c.Env[i], c.Locals[i].Type)
			return TVar{len(c.Locals) - 1 - i}, c.Locals[i].Type
		}
		if c.Pure && (e.Name == "any" || e.Name == "Interval" || e.Name == "Path" || e.Name == "Transport" || e.Name == "CloseBox" || e.Name == "ByArithmetic" || e.Name == "ByLogic" || e.Name == "SameByLogic" || e.Name == "PathFromConversion" || e.Name == "SumFields") {
			if c.Owner && !c.Spec {
				fail(e.At, "%s can't be used here. If it's for Transport, put that in a pure func, and call that", e.Name)
			}
			fail(e.At, "%s can't be used like this in a pure func, only in a proof", e.Name)
		}
		if g := c.Globals[e.Name]; g != nil {
			if g.checked() {
				c.misplaced(e)
			}
			if g.Proof && c.Pure && !c.Spec && !c.Erased {
				fail(e.At, "%s is a proof, and proofs are erased, so a pure func can't use it", e.Name)
			}
			if c.Pure && g.Con != nil && g.Con.Dims > 0 {
				fail(e.At, "%s is a path, and paths are erased, so a pure func can't use it", e.Name)
			}
			if len(g.Requires) > 0 {
				fail(e.At, "%s has a requires, so it must be called directly with all its arguments", e.Name)
			}
			return TRef{g.Val}, g.Type
		}
		switch e.Name {
		case "any":
			return TUniv{Level: 0}, VUniv{Level: 1}
		case anyName:
			return quote(0, vAny), VUniv{Level: 0}
		case "byte":
			return TPrim{Op: "uint8"}, VUniv{Level: 0}
		case "rune":
			return TPrim{Op: "int32"}, VUniv{Level: 0}
		case "int", "bool", "string", "error", "uint", "int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64", "float32", "float64", "complex64", "complex128":
			return TPrim{Op: e.Name}, VUniv{Level: 0}
		case "true", "false":
			return TLit{e.Name == "true"}, vBool
		case "Build":
			fail(e.At, "write Build[A](n, func(i int) A { ... })")
		case "len", "cap", "make", "append", "copy", "panic", "delete", "close":
			fail(e.At, "%s has to be called right here, as in %s(...)", e.Name, e.Name)
		case "nil":
			fail(e.At, "nil has no type of its own, so it can only be used where a pointer is needed")
		case "owns", "reads", "sends", "receives", "shared", "frozen", "volatile", "old", "owed", "coming", "drained", "arrives", "ends", "ended", "whenIs":
			fail(e.At, "%s needs one argument, as in %s(p)", e.Name, e.Name)
		case aStruct:
			fail(e.At, "struct without { } is only allowed as the type of a parameter, as in [T struct]")
		case "SumFields":
			fail(e.At, "SumFields needs a func and at least one struct, as in SumFields(Differ, have, want)")
		case "Interval":
			fail(e.At, "Interval is only allowed as the type of a parameter")
		case "Path":
			fail(e.At, "Path needs its two ends: Path(from, to), or Path(Type, from, to)")
		case "Transport":
			fail(e.At, "Transport needs four arguments: Transport(line of types, from, to, value)")
		}
		fail(e.At, "undefined: %s\n    if it's ordinary Go, say what you believe about it first, as in: trusted var %s int", e.Name, e.Name)

	case *Sel:
		return c.field(e)

	case *Known:
		return c.quote(e.V), e.Ty

	case *TypeAssert:
		_, v, ty := c.asserted(e)
		return c.quote(v), ty

	case *computed:
		v, ty := e.F(c)
		return c.quote(v), ty

	case *Str:
		s, err := strconv.Unquote(e.Lit)
		if err != nil {
			fail(e.At, "%v", err)
		}
		return TLit{s}, VPrim{Op: "string"}

	case *SliceLit:
		return c.sliceLit(c.fill(e).(*SliceLit))

	case *Part:
		return c.part(e)

	case *Tuple:
		fail(e.List[1].Pos(), "there is one result too many here")

	case *StructLit:
		if x := c.fill(e); x != Expr(e) {
			return c.inferExpr(x)
		}
		t, ty := c.structLit(e)
		c.noMutex(e.Pos(), ty)
		return t, ty

	case *Deref:
		return c.deref(e)

	case *Routine:
		fail(e.At, "this func does more than give a value, so only a checked func can have it")

	case *AddressOf:
		if !c.Owner {
			fail(e.At, "only a checked func can make a pointer")
		}
		fail(e.At, "give this pointer a name first, as in p := &T{...}")

	case *Num:
		return TLit{e.N}, vInt

	case *ChanType:
		return c.chanType(e)

	case *Recv:
		if c.Spec || !c.Owner {
			c.receive(e, false, nil) // reports that it can't be done
		}
		fail(e.At, "give this receive a line of its own first: x := <-...")

	case *EmptyStruct:
		if e.Value {
			return c.quote(c.zero(emptyStruct)), emptyStruct
		}
		return TPrim{Op: emptyStruct.Op}, VUniv{Level: 0}

	case *MapType:
		return c.mapType(e)

	case *MapLit:
		return c.mapLit(c.fill(e).(*MapLit))

	case *Ellipsis:
		fail(e.At, "... only works at the end of the parameters of a trusted func, as ...any")

	case *ArrayType:
		return c.arrayType(e)

	case *Fixed:
		t, ty := c.deref(e.X)
		return fix(t), ty

	case *Slice:
		t, l := c.typ(e.Elem)
		return TPrim{Op: "[]", Args: []Term{t}}, VUniv{Level: l}

	case *Unary:
		return c.unary(e)

	case *Not:
		return TIf{c.check(e.X, vBool), TLit{false}, TLit{true}}, vBool

	case *Binary:
		return c.binary(e)

	case *Results:
		return c.resultsType(e)

	case *FuncType:
		if len(e.Params) == 0 {
			t, l := c.typ(e.Result)
			return TPrim{Op: nullary, Args: []Term{t}}, VUniv{Level: l}
		}
		t, l := c.telescope(e.Params, e.Result)
		return t, VUniv{Level: l}

	case *FuncLit:
		t, _ := c.telescope(e.Type.Params, e.Type.Result)
		ty := eval(c.Env, t)
		return c.check(e, ty), ty

	case *Call:
		if id := c.instance(e); id != nil {
			return c.infer(id)
		}
		e = c.method(e)
		if t, ty, ok := c.special(e); ok {
			return t, ty
		}
		if t, ty := c.build(e); t != nil {
			return t, ty
		}
		if t, ty := c.old(e); t != nil {
			return t, ty
		}
		if id, ok := e.Fn.(*Ident); ok && id.Name == "fmt.Sprintf" && c.Globals[id.Name] != nil && len(e.Args) > 0 {
			var args []argument
			for _, a := range e.Args[1:] {
				args = append(args, argument{Expr: a})
			}
			if f, ok := e.Args[0].(*Str); ok { // text with %s and %d is a value like any other
				text, _ := strconv.Unquote(f.Lit)
				if v := c.formatted(VLit{text}, args); v != nil {
					return c.quote(v), VPrim{Op: "string"}
				}
			}
		}
		if id, ok := e.Fn.(*Ident); ok && id.Name == "Path" && c.lookup("Path") < 0 && !c.Pure {
			if len(e.Args) == 2 {
				t, l := c.equation(id.At, e.Args[0], e.Args[1])
				return t, VUniv{Level: l}
			}
			if len(e.Args) != 3 {
				fail(id.At, "Path needs its two ends: Path(from, to), or Path(Type, from, to)")
			}
			a, l := c.typ(e.Args[0])
			av := eval(c.Env, a)
			return TPath{a, c.check(e.Args[1], av), c.check(e.Args[2], av)}, VUniv{Level: l}
		}
		if id, ok := e.Fn.(*Ident); ok && id.Name == "Transport" && c.lookup("Transport") < 0 && c.Pure {
			return c.transportKept(e, id)
		}
		if id, ok := e.Fn.(*Ident); ok && id.Name == "Transport" && c.lookup("Transport") < 0 {
			if len(e.Args) != 4 {
				fail(id.At, "Transport needs four arguments: Transport(line of types, from, to, value)")
			}
			// The only new typing rule of lesson 2. A line of types is a
			// function from Interval to any.
			toAny := VPi{"i", VInterval{}, func(Value) Value { return VUniv{Level: 0} }}
			line := c.check(e.Args[0], toAny)
			from := c.check(e.Args[1], VInterval{})
			to := c.check(e.Args[2], VInterval{})
			lv := eval(c.Env, line)
			a := c.check(e.Args[3], apply(lv, eval(c.Env, from)))
			return TCoe{line, from, to, a}, apply(lv, eval(c.Env, to))
		}
		if id, ok := e.Fn.(*Ident); ok && !c.Pure && c.lookup(id.Name) < 0 {
			switch id.Name {
			case "CloseBox":
				return c.comp(e)
			case "ByArithmetic":
				return c.arith(e)
			case "ByLogic":
				return c.logic(e)
			case "SameByLogic":
				return c.sameByLogic(e)
			case "PathFromConversion":
				return c.conversion(e)
			case "SumFields":
				return c.sumFields(e)
			}
		}
		if id, ok := e.Fn.(*Ident); ok && id.Name == "len" && c.lookup("len") < 0 {
			if len(e.Args) != 1 {
				fail(id.At, "len needs one argument")
			}
			xs, ty := c.peek(e.Args[0])
			if s, ok := ty.(VPrim); !ok || !isList(ty) && s.Op != "map" && !isString(ty) {
				fail(e.Args[0].Pos(), "len needs a slice, a map or a string, but this has type %s", c.show(ty))
			}
			return TPrim{Op: "len", Args: []Term{xs}}, vInt
		}
		// F[A](x) is a call of a call. Unpack it, to see all of F's arguments.
		var args []argument
		var head Expr = e
		for call, ok := head.(*Call); ok; call, ok = head.(*Call) {
			if id, ok := call.Fn.(*Ident); ok && call != e && c.lookup(id.Name) < 0 &&
				(id.Name == "Path" || id.Name == "Transport" || id.Name == "CloseBox" || id.Name == "ByArithmetic" || id.Name == "ByLogic" || id.Name == "SameByLogic" || id.Name == "PathFromConversion" || id.Name == "SumFields" || id.Name == "len") {
				break // these are complete on their own
			}
			if id, ok := call.Fn.(*Ident); ok && call != e && c.Spec && !call.Bracket && c.lookup(id.Name) < 0 && c.Globals[id.Name] == nil &&
				(id.Name == "old" || id.Name == "put" || id.Name == "delete") {
				break // and so are these, in a contract
			}
			var these []argument
			for _, a := range call.Args {
				these = append(these, argument{Expr: a, bracket: call.Bracket})
			}
			args, head = append(these, args...), call.Fn
		}
		var g *Global // set if there is a contract to check
		if id, ok := head.(*Ident); ok && c.lookup(id.Name) < 0 {
			if g = c.Globals[id.Name]; g != nil && len(g.Requires)+len(g.Ensures) == 0 {
				g = nil
			}
		}
		var fn Term
		var ty Value
		var vals Env
		if c.isSelf(head) {
			args = c.ownTypes(head, args)
			var own []Expr
			for _, a := range args[:min(len(args), c.Self.Arity)] {
				own = append(own, a.Expr)
			}
			fn, ty = c.recurse(e, own)
			args = args[len(own):]
		} else if g == nil {
			in := c
			in.Named = c.Named || c.Spec
			if fn, ty = in.peek(head); isFunc(ty) {
				if v := eval(c.Env, fn); !c.isPure(v) {
					c.callsOther(head, v, ty)
				}
			}
		} else {
			fn, ty = TRef{g.Val}, g.Type
		}
		if !c.isSelf(head) {
			args = c.complete(e, head, ty, args, need)
			if g != nil && len(args) < g.Arity && len(g.Requires) > 0 {
				c.infer(head) // reports that a full call is needed
			}
		}
		for _, arg := range args {
			switch f := ty.(type) {
			case VPi:
				a := c.arg(arg, f.Dom)
				v := eval(c.Env, a)
				fn, ty = TApp{fn, a}, f.Cod(v)
				if vals = append(vals, v); g != nil && len(vals) == g.Arity {
					// The caller must prove what the function requires.
					for _, r := range g.Requires {
						c.mustProve(e.Pos(), "what "+head.(*Ident).Name+" requires", eval(vals[:g.Arity:g.Arity], r))
					}
					c.learn(g, vals[:g.Arity:g.Arity], eval(c.Env, fn))
				}
			case VPrim:
				if f.Op == "map" && arg.bracket {
					_, v := c.lookUp(eval(c.Env, fn), f, arg.Expr)
					fn, ty = c.quote(v), f.Args[1]
					continue
				}
				if isString(f) && arg.bracket {
					i := c.index(arg.Expr)
					c.inside(arg.Pos(), eval(c.Env, i), eval(c.Env, fn))
					fn, ty = TPrim{Op: cutTo + "uint8", Args: []Term{TPrim{Op: "at", Args: []Term{fn, i}}}}, VPrim{Op: "uint8"}
					continue
				}
				if !isList(f) || !arg.bracket {
					fail(arg.Pos(), "can't call a value of type %s", c.show(ty))
				}
				i := c.index(arg.Expr)
				iv, xv := eval(c.Env, i), eval(c.Env, fn)
				tooFar(arg.Pos(), iv, f)
				c.inside(arg.Pos(), iv, xv)
				fn, ty = TPrim{Op: "at", Args: []Term{fn, i}}, f.Args[0]
			case VPath:
				d := c.check(arg.Expr, VInterval{})
				q := func(v Value) Term { return c.quote(v) }
				fn, ty = TPApp{fn, q(f.L), q(f.R), d}, f.Type
			default:
				fail(arg.Pos(), "too many arguments: the function part has type %s", c.show(ty))
			}
		}
		return fn, ty
	}
	panic(fmt.Sprintf("infer: %T", e))
}

// binary handles Go's operators. && and || are ifs, which gives short-circuit
// evaluation: the right side may rely on how the left side turned out.
func (c Ctx) binary(e *Binary) (Term, Value) {
	if e.Op == token.LAND || e.Op == token.LOR {
		l := c.check(e.L, vBool)
		if v := eval(c.Env, l); c.Spec && c.settledBy(v, e.Op == token.LOR) {
			// The right side can be about memory that isn't there in this case.
			return TLit{e.Op == token.LOR}, vBool
		}
		r := c.assume(eval(c.Env, l), e.Op == token.LAND).check(e.R, vBool)
		if e.Op == token.LAND {
			return TIf{l, r, TLit{false}}, vBool
		}
		return TIf{l, TLit{true}, r}, vBool
	}
	if e.Op == token.EQL || e.Op == token.NEQ {
		// Only for types where this agrees with Path. On a Bag it would tell
		// apart what Swap says is equal.
		if id, ok := e.L.(*Ident); ok && id.Name == "nil" && c.lookup("nil") < 0 {
			e = &Binary{e.At, e.Op, e.R, e.L}
		}
		if c.flexible(e.L) { // its type depends on the other side
			e = &Binary{e.At, e.Op, e.R, e.L}
		}
		e = &Binary{e.At, e.Op, c.named(e.L), c.named(e.R)}
		in := c
		in.Need = vInt
		in.Peek = isNil(e.R) && c.lookup("nil") < 0
		l, ty := in.infer(e.L)
		if t := c.sameTerm(ty, l, e.R); t != nil {
			if e.Op == token.EQL {
				return t, vBool
			}
			if isArray(ty) && arrayLen(ty) <= 8 { // some element is another one then
				if each := c.goEqual(ty, l, c.check(e.R, ty)); each != nil {
					t = each
				}
			}
			return TIf{t, TLit{false}, TLit{true}}, vBool
		}
		if isPointer(ty) || isChan(ty) {
			same := TPrim{Op: "same", Args: []Term{l, c.check(e.R, ty)}}
			if e.Op == token.EQL {
				return same, vBool
			}
			return TIf{same, TLit{false}, TLit{true}}, vBool
		}
		if p, ok := ty.(VPrim); ok && p.Op == "bool" {
			r := c.check(e.R, vBool)
			not := TIf{r, TLit{false}, TLit{true}}
			if e.Op == token.EQL {
				return TIf{l, r, not}, vBool
			}
			return TIf{l, not, r}, vBool
		} else if isNum(ty) {
			same := TPrim{Op: "==", Args: []Term{l, c.check(e.R, ty)}}
			if e.Op == token.EQL {
				return same, vBool
			}
			return TIf{same, TLit{false}, TLit{true}}, vBool
		} else if isFloat(ty) || isComplex(ty) {
			op := "f=="
			if isComplex(ty) {
				op = "c=="
			}
			same := TPrim{Op: op, Args: []Term{l, c.check(e.R, ty)}}
			if e.Op == token.EQL {
				return same, vBool
			}
			return TIf{same, TLit{false}, TLit{true}}, vBool
		} else {
			if same := c.goEqual(ty, l, c.check(e.R, ty)); same != nil {
				if e.Op == token.EQL {
					return same, vBool
				}
				return TIf{same, TLit{false}, TLit{true}}, vBool
			}
			fail(e.Pos(), "a %s that gives a bool compares ints, bools, strings, errors or pointers, but this has type %s", e.Op, c.show(ty))
		}
	}
	if e.Op == token.ADD {
		e = &Binary{e.At, e.Op, c.named(e.L), c.named(e.R)}
		in := c
		in.Need = vInt
		first, second := e.L, e.R
		if c.flexible(first) {
			first, second = second, first
		}
		if _, ty := in.infer(first); isString(ty) {
			return TPrim{Op: opaque + "join", Args: []Term{c.check(e.L, ty), c.check(e.R, ty)}}, ty
		}
	}
	if e.Op == token.SHL || e.Op == token.SHR {
		var ty Value = vInt
		if !c.flexible(e.L) {
			_, ty = c.number(e.L)
		}
		return c.shift(e, ty), ty
	}
	l, r, ty := c.numbers(e.L, e.R)
	if isString(ty) {
		return c.stringOrder(e, l, r), vBool
	}
	if _, isVar := ty.(VVar); isVar {
		return c.boundOrder(e, l, r, ty)
	}
	if isFloat(ty) || isComplex(ty) {
		switch e.Op {
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			if isComplex(ty) {
				fail(e.At, "complex numbers have no order")
			}
			switch e.Op {
			case token.GTR:
				l, r = r, l
			case token.GEQ:
				l, r = r, l
			}
			if e.Op == token.LSS || e.Op == token.GTR {
				return TPrim{Op: "f<", Args: []Term{l, r}}, vBool
			}
			return TPrim{Op: "f<=", Args: []Term{l, r}}, vBool
		case token.ADD, token.SUB, token.MUL, token.QUO:
			return c.floatOp(e.At, e.Op, l, r, ty), ty
		}
		fail(e.At, "%s doesn't work on a %s", e.Op, c.show(ty))
	}
	switch e.Op {
	case token.LSS, token.LEQ:
		return compare(e.Op.String(), l, r, ty), vBool
	case token.GTR:
		return compare("<", r, l, ty), vBool
	case token.GEQ:
		return compare("<=", r, l, ty), vBool
	case token.QUO, token.REM:
		zero := prim("==", eval(c.Env, r), VLit{int64(0)})
		if k, ok := c.constant(e.R); ok && constant.Sign(k.val) == 0 { // also in code that never runs
			fail(e.R.Pos(), "this divisor is 0")
		}
		c.mustProve(e.R.Pos(), "that this divisor isn't zero", negate(zero))
		return arithmetic(e.Op, l, r, ty), ty
	case token.ADD, token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT:
		return arithmetic(e.Op, l, r, ty), ty
	}
	fail(e.At, "the operator %s isn't supported yet", e.Op)
	return nil, nil
}

// special handles Go's own funcs, and conversions such as Offset(x).
func (c Ctx) special(e *Call) (Term, Value, bool) {
	if c.builtinCall(e, "make") != nil {
		t, ty := c.makeSlice(e)
		return t, ty, true
	}
	if c.builtinCall(e, "append") != nil {
		if !c.Spec && !(len(e.Args) > 0 && c.appendsToNew(e)) {
			fail(e.Pos(), "append only works as x = append(x, ...), on a line of its own, or if nobody else has x")
		}
		t, ty := c.appendCall(e)
		return t, ty, true
	}
	if c.builtinCall(e, "cap") != nil {
		fail(e.Pos(), "cap only works in a checked func, and not in a contract: slices that are equal can differ in it")
	}
	for _, name := range []string{"copy", "panic", "close"} {
		if c.builtinCall(e, name) != nil {
			fail(e.Pos(), "%s has no result here, so it needs a line of its own", name)
		}
	}
	if t, ty := c.specCall(e); t != nil {
		return t, ty, true
	}
	if t, ty := c.cloneCall(e); t != nil {
		return t, ty, true
	}
	if s, ok := e.Fn.(*Slice); ok && len(e.Args) == 1 { // []byte(s), which copies them
		t, _ := c.typ(s)
		ty := eval(c.Env, t)
		if isNil(e.Args[0]) {
			return c.quote(c.zero(ty)), ty, true
		}
		x, from := c.peek(e.Args[0])
		if !isString(from) {
			fail(e.Pos(), "this only works for a string here. A slice that has another type is still the same slice, and not a copy")
		}
		if equal(c.level(), ty, prim("[]", VPrim{Op: "uint8"})) {
			return c.quote(bytesOf(eval(c.Env, x))), ty, true
		}
		if equal(c.level(), ty, prim("[]", VPrim{Op: "int32"})) {
			return TPrim{Op: opaque + "[]rune", Args: []Term{x}}, ty, true
		}
		fail(e.Pos(), "a string can only become a []byte or a []rune")
	}
	id, ok := e.Fn.(*Ident)
	if !ok || e.Bracket || len(e.Args) != 1 || c.lookup(id.Name) >= 0 {
		return nil, nil, false
	}
	g := c.Globals[id.Name]
	if g == nil && !basic(id.Name) || g != nil && (g.Decl == nil || g.Decl.Kind != "type" && (g.Decl.Kind != "trusted" || g.Decl.Sort != "type" || g.Decl.Result == nil) || len(g.Decl.TParams) > 0) {
		return nil, nil, false
	}
	t, _ := c.typ(id)
	ty := eval(c.Env, t)
	if isNum(ty) || isFloat(ty) {
		return c.convert(e.Args[0], ty), ty, true
	}
	if p, ok := ty.(VPrim); ok && p.Op == "string" {
		if c.flexible(e.Args[0]) {
			return c.check(e.Args[0], ty), ty, true
		}
		x, from := c.peek(e.Args[0]) // this copies the bytes
		if isNum(from) || equal(c.level(), from, prim("[]", VPrim{Op: "int32"})) {
			return TPrim{Op: opaque + "runes", Args: []Term{x}}, ty, true
		}
		if equal(c.level(), from, prim("[]", VPrim{Op: "uint8"})) {
			return TPrim{Op: opaque + "string", Args: []Term{x}}, ty, true
		}
	}
	return c.check(e.Args[0], ty), ty, true
}

// sameTerm is l == r for types other than int and bool. A contract may compare
// anything. Code may only do so where Go's == means the same.
func (c Ctx) sameTerm(ty Value, l Term, r Expr) Term {
	p, prim := ty.(VPrim)
	isNil := false
	if id, ok := r.(*Ident); ok {
		isNil = id.Name == "nil" && c.lookup("nil") < 0
		if isNil && isSlice(ty) {
			fail(id.At, "the checker can't tell nil from an empty slice, so use len instead")
		}
		if isNil && isMap(ty) {
			return TIf{TPrim{Op: "made", Args: []Term{l}}, TLit{false}, TLit{true}}
		}
	}
	bound := c.bound(ty)
	switch {
	case bound == comparable, c.Spec && isVar(ty):
	case bound == ordered:
		return TPrim{Op: "equal", Args: []Term{c.quote(ty), l, c.check(r, ty)}}
	case prim && p.Op == "string":
	case prim && isIface(ty) && (!isNil || p.Op == "error"):
		if !isNil && !c.Spec {
			c.comparesIfaces(r.Pos(), ty)
		}
	case !prim && isNil && isFunc(ty):
	case prim && isNilable(ty) && (isNil || isPointer(ty) || isChan(ty)):
	case c.Spec && prim && !isNum(p) && p.Op != "bool" && !isPointer(ty):
	case c.Spec && !prim:
		if d, ok := ty.(VData); !ok || !d.D.Struct {
			return nil
		}
	default:
		return nil
	}
	return c.fieldwise(ty, l, c.check(r, ty))
}

// fieldwise says that two values are the same. For structs, that is about each field.
func (c Ctx) fieldwise(ty Value, l, r Term) Term {
	if p, ok := ty.(VPrim); ok {
		if isNum(p) {
			return TPrim{Op: "==", Args: []Term{l, r}}
		}
		and := func(op string, rest Term) Term {
			return TIf{TPrim{Op: "==", Args: []Term{TPrim{Op: op, Args: []Term{l}}, TPrim{Op: op, Args: []Term{r}}}}, rest, TLit{false}}
		}
		switch p.Op {
		case "map":
			made := func(m Term) Term { return TPrim{Op: "made", Args: []Term{m}} }
			return TIf{TIf{made(l), made(r), TIf{made(r), TLit{false}, TLit{true}}}, and("len", TPrim{Op: "alike", Args: []Term{l, r, c.quote(p.Args[0]), c.quote(p.Args[1])}}), TLit{false}}
		case "bool":
			return TIf{l, r, TIf{r, TLit{false}, TLit{true}}}
		case "sync.Mutex", "sync.RWMutex":
			return TLit{true}
		case "[]", "array": // the prover doesn't know types, so the lengths help it
			all := and("len", TPrim{Op: "same", Args: []Term{l, r, c.quote(p.Args[0])}})
			if isArray(ty) && arrayLen(ty) <= 8 { // or each element by itself
				var each Term = TLit{true}
				for i := arrayLen(ty) - 1; i >= 0; i-- {
					at := func(t Term) Term { return TPrim{Op: "at", Args: []Term{t, TLit{i}}} }
					each = TIf{c.fieldwise(p.Args[0], at(l), at(r)), each, TLit{false}}
				}
				all = TIf{each, TLit{true}, all}
			}
			return all
		}
	}
	d, ok := ty.(VData)
	if !ok || !d.D.Struct {
		return TPrim{Op: "same", Args: []Term{l, r}}
	}
	var all Term = TLit{true}
	for i := len(d.D.Names) - 1; i >= 0; i-- {
		f := &Sel{Name: d.D.Names[i]}
		x, fty := c.structField(f, l, d)
		y, _ := c.structField(f, r, d)
		all = TIf{c.fieldwise(fty, x, y), all, TLit{false}}
	}
	return all
}

// settledBy reports whether v is known to be b.
func (c Ctx) settledBy(v Value, b bool) bool {
	if !b {
		v = negate(v)
	}
	return c.proves(v)
}

// ---- Reading values back, as terms and as text

func (c Ctx) quote(v Value) Term { return quote(c.level(), v) }

func quote(n int, v Value) Term {
	switch v := v.(type) {
	case VUniv:
		return TUniv(v)
	case VInterval:
		return TInterval{}
	case VEnd:
		return TEnd{v.One}
	case VVar:
		return quoteVar(n, v)
	case VConv:
		return v.quote(n)
	case VIn:
		return TIn{quote(n, v.Dim), quote(n, v.A), quote(n, v.B)}
	case VOut:
		return TOut{quote(n, v.Dim), quote(n, v.X), quote(n, v.There)}
	case VLit:
		return TLit{v.V}
	case VPrim:
		args := make([]Term, len(v.Args))
		for i, a := range v.Args {
			args[i] = quote(n, a)
		}
		return TPrim{Op: v.Op, Args: args, Name: v.Name}
	case VRecord:
		return TRecord{v.Names, quoteAll(n, v.Vals)}
	case VProj:
		return TProj{quote(n, v.X), v.Name}
	case VData:
		return TData{v.D, quoteAll(n, v.Args)}
	case VCon:
		return TCon{v.C, quoteAll(n, v.Args), quoteAll(n, v.Dims), quoteAll(n, v.Params)}
	case VComp:
		sides := make([]TSide, len(v.Sides))
		for i, s := range v.Sides {
			sides[i] = TSide{quote(n, s.L), quote(n, s.R), quote(n, s.Tube)}
		}
		return TComp{quote(n, v.Type), quote(n, v.From), quote(n, v.To), quote(n, v.Cap), sides}
	case VElim:
		return TElim{v.D, quote(n, v.Motive), quoteAll(n, v.Cases), quote(n, v.X), quoteAll(n, v.Params), v.Field}
	case VLoop:
		var t Term = TLoop{v.N, quote(n, v.Cond), quote(n, v.Step), v.G, quoteAll(n, v.Of)}
		for _, a := range v.Args {
			t = TApp{t, quote(n, a)}
		}
		return t
	case VIf:
		return TIf{quote(n, v.Cond), quote(n, v.Then), quote(n, v.Else)}
	case VCoe:
		return TCoe{quote(n, v.Line), quote(n, v.From), quote(n, v.To), quote(n, v.Arg)}
	case VApp:
		if v.Ends != nil {
			return TPApp{quote(n, v.Fn), quote(n, v.Ends[0]), quote(n, v.Ends[1]), quote(n, v.Arg)}
		}
		return TApp{quote(n, v.Fn), quote(n, v.Arg)}
	case VPi:
		return TPi{v.Name, quote(n, v.Dom), quote(n+1, v.Cod(VVar{n, v.Name}))}
	case VLam:
		return TLam{v.Name, quote(n+1, v.Body(VVar{n, v.Name}))}
	case VPath:
		return TPath{quote(n, v.Type), quote(n, v.L), quote(n, v.R)}
	}
	panic(fmt.Sprintf("quote: %T", v))
}

func quoteAll(n int, vs []Value) []Term {
	out := make([]Term, len(vs))
	for i, v := range vs {
		out[i] = quote(n, v)
	}
	return out
}

func (c Ctx) show(v Value) string {
	names := make([]string, len(c.Locals))
	for i, l := range c.Locals {
		names[i] = l.Name
	}
	return show(names, v)
}

func show(names []string, v Value) string {
	under := func(name string, body func(Value) Value) (string, string) {
		if name == "_" {
			name = "x"
		}
		for used := true; used; {
			used = false
			for _, n := range names {
				if n == name {
					name, used = name+"'", true
				}
			}
		}
		return name, show(append(names[:len(names):len(names)], name), body(VVar{len(names), name}))
	}
	switch v := v.(type) {
	case VUniv:
		if v.Level == 0 {
			return "any"
		}
		return fmt.Sprintf("any%d", v.Level)
	case VInterval:
		return "Interval"
	case VEnd:
		if v.One {
			return "1"
		}
		return "0"
	case VVar:
		return names[v.Level]
	case VLit:
		if s, ok := v.V.(string); ok {
			return strconv.Quote(s)
		}
		return fmt.Sprint(v.V)
	case VPrim:
		var args []string
		for _, a := range v.Args {
			s := show(names, a)
			if p, ok := a.(VPrim); ok && len(v.Args) == 2 && len(p.Args) == 2 && p.Op != "at" {
				s = "(" + s + ")"
			}
			args = append(args, s)
		}
		switch {
		case v.Name != "":
			return v.Name
		case v.Op == fixedPtr:
			return "*" + args[0]
		case v.Op == "boxed":
			return strings.Join(args[1:], "")
		case v.Op == "unboxed":
			return args[1] + ".(" + strings.Trim(args[0], "\"") + ")"
		case v.Op == "kind":
			return "the type in " + args[0]
		case v.Op == "frozen":
			return "*" + args[0]
		case strings.HasPrefix(v.Op, ifacePrefix):
			return v.Op[len(ifacePrefix):]
		case v.Op == opaque+"join":
			for i, a := range v.Args { // a + b + c
				if isJoin(a) {
					args[i] = args[i][1 : len(args[i])-1]
				}
			}
			return args[0] + " + " + args[1]
		case strings.HasPrefix(v.Op, opaque):
			if name := v.Op[len(opaque):]; len(args) == 0 {
				return name
			} else {
				return name + "(" + strings.Join(args, ", ") + ")"
			}
		case v.Op == sumFields:
			return "SumFields(" + strings.Join(args[1:], ", ") + ")"
		case v.Op == "results":
			return "(" + strings.Join(args, ", ") + ")"
		case v.Op == "zero":
			return args[0] + "{}"
		case strings.HasPrefix(v.Op, "type "):
			return v.Op[len("type "):] + "[" + strings.Join(args, ", ") + "]"
		case v.Op == "build":
			return "Build(" + args[0] + ", " + args[1] + ")"
		case v.Op == "array":
			return "[" + args[1] + "]" + args[0]
		case v.Op == "[]" || v.Op == "*" && len(args) == 1:
			return v.Op + args[0]
		case v.Op == "nil":
			return "nil"
		case v.Op == "<-":
			return "<-" + args[0]
		case v.Op == "coming":
			return "the receiving end of a chan " + args[0]
		case v.Op == "ended" || v.Op == "ends":
			return v.Op + "(" + show(names, v.Args[0]) + ")"
		case v.Op == "drained":
			return "drained(" + args[0] + ")"
		case v.Op == "open":
			return "an open chan " + args[0]
		case v.Op == "chan" || v.Op == "<-chan" || v.Op == "chan<-":
			if p, ok := v.Args[0].(VPrim); ok && p.Op == "<-chan" {
				args[0] = "(" + args[0] + ")"
			}
			return v.Op + " " + args[0]
		case v.Op == "len":
			return "len(" + args[0] + ")"
		case v.Op == nullary:
			return strings.TrimSuffix("func() "+args[0], " ")
		case v.Op == noResult.Op:
			return ""
		case v.Op == "results":
			return "(" + strings.Join(args, ", ") + ")"
		case v.Op == "nil":
			return "nil"
		case v.Op == "at" || v.Op == "get":
			return args[0] + "[" + args[1] + "]"
		case v.Op == "same":
			return args[0] + " == " + args[1]
		case v.Op == "has":
			return args[0] + " has " + args[1]
		case v.Op == "made":
			return args[0] + " isn't nil"
		case v.Op == "map":
			return "map[" + args[0] + "]" + args[1]
		case v.Op == "none":
			return "nil"
		case v.Op == "empty":
			return "map{}"
		case v.Op == "put":
			return "put(" + strings.Join(args[:3], ", ") + ")"
		case v.Op == "del":
			return "delete(" + strings.Join(args[:2], ", ") + ")"
		case v.Op == "every":
			f := v.Args[1].(VLam)
			k, rest := under(f.Name, f.Body) // the rest is another func
			return "every(" + args[0] + ", func(" + k + ", " + strings.TrimPrefix(rest, "func(") + ")"
		case strings.HasPrefix(v.Op, cutTo):
			return v.Op[len(cutTo):] + "(" + args[0] + ")"
		case v.Op == "ufloat":
		case strings.HasPrefix(v.Op, "u") && len(args) == 2:
			return args[0] + " " + v.Op[1:] + " " + args[1]
		case len(args) == 0:
			return v.Op
		case v.Op == "+" && strings.HasPrefix(args[1], "-"):
			return args[0] + " - " + args[1][1:]
		}
		if s, ok := showFloat(v.Op, args); ok {
			return s
		}
		if v.Op == "same" || v.Op == "alike" {
			return args[0] + " == " + args[1]
		}
		return args[0] + " " + v.Op + " " + args[1]
	case VData, VCon:
		var name, open, end string
		var args []Value
		if d, ok := v.(VData); ok {
			name, args, open, end = d.D.Name, d.Args, "[", "]"
			if len(args) == 0 {
				return name
			}
		} else {
			con := v.(VCon)
			if con.C.D.Struct {
				var parts []string
				for i, a := range con.Args {
					parts = append(parts, con.C.D.Names[i]+": "+show(names, a))
				}
				return con.C.Name + "{" + strings.Join(parts, ", ") + "}"
			}
			name, args, open, end = con.C.Name, con.Args, "(", ")"
		}
		var parts []string
		for _, a := range args {
			parts = append(parts, show(names, a))
		}
		text := name + open + strings.Join(parts, ", ") + end
		if con, ok := v.(VCon); ok {
			for _, d := range con.Dims {
				text += "(" + show(names, d) + ")"
			}
		}
		return text
	case VComp:
		text := "CloseBox(" + show(names, v.Type) + ", " + show(names, v.From) + ", " + show(names, v.To) + ", " + show(names, v.Cap)
		for _, s := range v.Sides {
			text += ", When(" + show(names, s.L) + " == " + show(names, s.R) + ", " + show(names, s.Tube) + ")"
		}
		return text + ")"
	case VRecord:
		var parts []string
		for i, n := range v.Names {
			parts = append(parts, n+": "+show(names, v.Vals[i]))
		}
		return "{" + strings.Join(parts, ", ") + "}"
	case VConv:
		return "PathFromConversion(" + show(names, v.A) + ", " + show(names, v.B) + ", ...)(" + show(names, v.Dim) + ")"
	case VIn:
		return "(" + show(names, v.A) + " converted to " + show(names, v.B) + ")"
	case VOut:
		return "(" + show(names, v.X) + " converted)"
	case VProj:
		return show(names, v.X) + "." + v.Name
	case VElim:
		if v.D.Struct {
			return show(names, v.X) + "." + v.D.Names[v.whichField()]
		}
		return "(switch " + show(names, v.X) + " { ... })"
	case VLoop:
		var args []string
		for _, a := range v.Args {
			args = append(args, show(names, a))
		}
		if v.G != nil {
			var of []string
			for _, a := range v.Of {
				of = append(of, show(names, a))
			}
			call := v.G.Decl.Name + "(" + strings.Join(of, ", ") + ")"
			if !slices.ContainsFunc(v.Args, func(a Value) bool { _, ok := a.(VLit); return !ok }) {
				return call // nothing says yet how it ends
			}
			return "(the loop in " + call + " from " + strings.Join(args, ", ") + ")"
		}
		return "loop(" + strings.Join(args, ", ") + ")"
	case VIf:
		c, t, e := show(names, v.Cond), show(names, v.Then), show(names, v.Else)
		switch {
		case t == "false" && e == "true":
			if p, ok := v.Cond.(VPrim); ok && (p.Op == "==" || p.Op == "same") {
				return show(names, p.Args[0]) + " != " + show(names, p.Args[1])
			}
			return "!(" + c + ")"
		case e == "false":
			return "(" + c + " && " + t + ")"
		case t == "true":
			return "(" + c + " || " + e + ")"
		}
		return "(if " + c + " { " + t + " } else { " + e + " })"
	case VCoe:
		return "Transport(" + strings.Join([]string{show(names, v.Line), show(names, v.From), show(names, v.To), show(names, v.Arg)}, ", ") + ")"
	case VApp:
		f := show(names, v.Fn)
		return f + "(" + show(names, v.Arg) + ")"
	case VPi:
		x, cod := under(v.Name, v.Cod)
		return "func(" + x + " " + show(names, v.Dom) + ") " + cod
	case VLam:
		x, body := under(v.Name, v.Body)
		return "func(" + x + ") { return " + body + " }"
	case VPath:
		return "Path(" + strings.Join([]string{show(names, v.Type), show(names, v.L), show(names, v.R)}, ", ") + ")"
	}
	panic(fmt.Sprintf("show: %T", v))
}
