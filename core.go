package main

// core.go: the type theory itself. Terms are evaluated to Values, and two
// terms are "definitionally equal" when their Values match. This is what
// Lean's `rfl` does, and the technique is normalisation by evaluation.

import (
	"fmt"
	"strings"
)

// ---- Terms: elaborated syntax. Variables are de Bruijn indices.

type Term interface{}

type (
	TVar      struct{ Ix int }    // 0 is the innermost binder
	TRef      struct{ Val Value } // a finished top-level declaration
	TUniv     univ
	TInterval struct{}           // Interval, the interval
	TEnd      struct{ One bool } // 0 or 1
	TPi       struct {           // func(x Dom) Cod
		Name     string
		Dom, Cod Term
	}
	TLam struct { // the only lambda: used for functions AND for paths
		Name string
		Body Term
	}
	TApp  struct{ Fn, Arg Term }
	TPath struct{ Type, L, R Term } // Path(Type, L, R)
	// Applying a path. It carries the endpoints, so that an unknown path p
	// still computes: p(0) is L and p(1) is R.
	TPApp struct{ Path, L, R, Dim Term }
	// Transport(Line, From, To, Arg). Line is a function from Interval to types. Arg lives
	// in the type at From, and the result lives in the type at To.
	TCoe struct{ Line, From, To, Arg Term }

	// Lesson 3: ordinary data.
	TLit  struct{ V any } // an int64, a bool, a string, a float64 or a complex128
	TPrim struct {        // built-in types and operations, listed at prim
		Op   string
		Args []Term
		Name string // for a type: see VPrim
	}
	TIf struct{ Cond, Then, Else Term }

	// Lesson 4.
	TLet struct { // Body sees all of Vals as its innermost variables
		Vals []Term
		Body Term
	}
	// TLoop is a function of the N variables that the loop changes. Both parts
	// are functions of self (the loop itself) and those N variables. Step is
	// one round: it calls self to go round again, or gives the final result.
	TLoop struct {
		N          int
		Cond, Step Term
		G          *Global // the pure func that it's in, and its arguments
		Of         []Term
	}

	// Lesson 5.
	TData struct { // Option[A]
		D    *Data
		Args []Term
	}
	TRecord struct { // a value of a bundle
		Names []string
		Vals  []Term
	}
	TProj struct {
		X    Term
		Name string
	}
	TCon struct { // Some(x)
		C    *DataCon
		Args []Term
		// For a path constructor: how far along each of its dimensions this
		// is, and the data type's parameters, which its ends may need.
		Dims, Params []Term
	}
	// TComp is CloseBox(Type, From, To, Cap, When(L == R, Tube), ...).
	TComp struct {
		Type, From, To, Cap Term
		Sides               []TSide
	}
	TSide struct{ L, R, Tube Term }
	// TElim takes X apart. Motive gives the result's type for each X. Each case
	// is a function of the constructor's fields, and then of the results for
	// those fields that are smaller values of the same data type.
	TElim struct {
		D      *Data
		Motive Term
		Cases  []Term
		X      Term
		Params []Term // for a field of a struct: the struct's type arguments
		Field  int    // and which one it is, counted from 1
	}
)

// ---- Values: results of evaluation.

type Value interface{}

type (
	VUniv     univ
	VInterval struct{}
	VEnd      struct{ One bool }
	VPi       struct {
		Name string
		Dom  Value
		Cod  func(Value) Value // a Go closure is all the substitution we need
	}
	VLam struct {
		Name string
		Body func(Value) Value
	}
	VPath struct{ Type, L, R Value }
	// Stuck values: a variable, or an application that can't go further.
	VVar struct {
		Level int // counted from the outside, so it never needs shifting
		Name  string
	}
	VApp struct {
		Fn, Arg Value
		Ends    *[2]Value // set if Fn is a path: its values at 0 and 1
	}
	VCoe struct{ Line, From, To, Arg Value }

	VLit  struct{ V any }
	VPrim struct {
		Op   string
		Args []Value
		// The name of a type that was declared as another one, such as type Offset int.
		// It says which methods it has. The theory takes the two for the same, because Go
		// has seen to it that they aren't mixed up.
		Name string
	}
	VIf struct{ Cond, Then, Else Value } // stuck: Cond isn't known yet

	VData struct {
		D    *Data
		Args []Value
	}
	VRecord struct {
		Names []string
		Vals  []Value
	}
	VProj struct { // stuck: X is a parameter
		X    Value
		Name string
	}
	VCon struct {
		C            *DataCon
		Args         []Value
		Dims, Params []Value
	}
	VComp struct { // stuck, see comp.go
		Type, From, To, Cap Value
		Sides               []VSide
	}
	VSide struct{ L, R, Tube Value }
	VElim struct { // stuck: X isn't known yet
		D      *Data
		Motive Value
		Cases  []Value
		X      Value
		Params []Value
		Field  int
	}

	VLoop struct { // stuck: not all of Args are here, or Cond isn't known yet
		N          int
		Cond, Step Value
		Args       []Value
		G          *Global // see ensuredIn
		Of         []Value
	}
)

type Env []Value

type Data struct {
	Name  string
	Cons  []*DataCon
	Paths bool // whether some constructor is a path
	Open  bool // still being declared

	// For a struct, which has one constructor. See struct.go.
	Struct   bool
	Names    []string // of its fields
	Embedded []string // those that have the name of their type
	Partial  bool     // it may have other fields too, see trust
	Missing  []string // and some of their names
	Requires []Term   // conditions on its type parameters and fields
	Mutex    string   // the field that is a sync.Mutex, if there is one
	RW       bool     // whether that is a sync.RWMutex
	Steady   []int    // the fields that nobody needs the mutex for, see locks.go
	Guards   []Expr   // conditions about memory that the fields point to, see owns.go
}

type DataCon struct {
	D      *Data
	Name   string
	Tag    int
	Params int
	Fields []Term // types, which may use the data type's parameters
	Rec    []bool // whether a field is a smaller value of the same type
	Path   Term   // for a path constructor: its type, given parameters and fields
	Dims   int    // how many dimensions that path has
}

func evalAll(env Env, ts []Term) []Value {
	out := make([]Value, len(ts))
	for i, t := range ts {
		out[i] = eval(env, t)
	}
	return out
}

// elim runs a switch. A recursive call on a smaller value is just elim again,
// so it always ends.
func elim(e VElim, x Value) Value {
	switch x := x.(type) {
	case VCon:
		out := e.Cases[x.C.Tag]
		for _, a := range x.Args {
			out = apply(out, a)
		}
		for _, d := range x.Dims {
			out = apply(out, d)
		}
		for i, a := range x.Args {
			if x.C.Rec[i] {
				out = apply(out, elim(e, a))
			}
		}
		return out
	case VComp:
		if e.D.Paths {
			return elimComp(e, x)
		}
	case VIf:
		return choose(x.Cond, func() Value { return elim(e, x.Then) }, func() Value { return elim(e, x.Else) })
	case VPrim:
	}
	e.X = x
	return e
}

func eval(env Env, t Term) Value {
	// Closures below keep env, so extending must always copy.
	bind := func(body Term) func(Value) Value {
		return func(v Value) Value {
			return eval(append(env[:len(env):len(env)], v), body)
		}
	}
	switch t := t.(type) {
	case TVar:
		return env[len(env)-1-t.Ix]
	case TRef:
		return t.Val
	case TUniv:
		return VUniv(t)
	case TInterval:
		return VInterval{}
	case TEnd:
		return VEnd{t.One}
	case TPi:
		return VPi{t.Name, eval(env, t.Dom), bind(t.Cod)}
	case TLam:
		return VLam{t.Name, bind(t.Body)}
	case TApp:
		return apply(eval(env, t.Fn), eval(env, t.Arg))
	case TPath:
		return VPath{eval(env, t.Type), eval(env, t.L), eval(env, t.R)}
	case TPApp:
		// The one new computation rule of this lesson.
		return walk(eval(env, t.Path), eval(env, t.L), eval(env, t.R), eval(env, t.Dim))
	case TCoe:
		return coe(eval(env, t.Line), eval(env, t.From), eval(env, t.To), eval(env, t.Arg))
	case TLit:
		return VLit{t.V}
	case TPrim:
		args := make([]Value, len(t.Args))
		for i, a := range t.Args {
			args[i] = eval(env, a)
		}
		v := prim(t.Op, args...)
		if p, ok := v.(VPrim); ok && t.Name != "" {
			p.Name = t.Name
			return p
		}
		return v
	case TIf:
		return choose(eval(env, t.Cond), func() Value { return eval(env, t.Then) }, func() Value { return eval(env, t.Else) })
	case TRecord:
		return VRecord{t.Names, evalAll(env, t.Vals)}
	case TConvPath:
		parts := t.T.eval(env, nil)
		return VLam{"i", func(i Value) Value {
			parts.Dim = i
			return conv(parts)
		}}
	case TConv:
		return conv(t.eval(env, eval(env, t.Dim)))
	case TIn:
		return into(eval(env, t.Dim), eval(env, t.A), eval(env, t.B))
	case TOut:
		return out(eval(env, t.Dim), eval(env, t.X), eval(env, t.There))
	case TProj:
		return proj(eval(env, t.X), t.Name)
	case TData:
		return VData{t.D, evalAll(env, t.Args)}
	case TCon:
		return construct(VCon{t.C, evalAll(env, t.Args), evalAll(env, t.Dims), evalAll(env, t.Params)})
	case TComp:
		sides := make([]VSide, len(t.Sides))
		for i, s := range t.Sides {
			sides[i] = VSide{eval(env, s.L), eval(env, s.R), eval(env, s.Tube)}
		}
		return compose(eval(env, t.Type), eval(env, t.From), eval(env, t.To), eval(env, t.Cap), sides)
	case TElim:
		return elim(VElim{D: t.D, Field: t.Field, Motive: eval(env, t.Motive), Cases: evalAll(env, t.Cases), Params: evalAll(env, t.Params)}, eval(env, t.X))
	case TLet:
		inner := env[:len(env):len(env)]
		for _, v := range t.Vals {
			inner = append(inner, eval(env, v))
		}
		return eval(inner, t.Body)
	case TLoop:
		l := VLoop{N: t.N, Cond: eval(env, t.Cond), Step: eval(env, t.Step), G: t.G}
		for _, a := range t.Of {
			l.Of = append(l.Of, eval(env, a))
		}
		return l
	}
	panic(fmt.Sprintf("eval: %T", t))
}

// fuel limits how many rounds of loops the checker runs. Without it, checking
// could take as long as running the program. Out of fuel, a loop stays stuck.
var fuel int

// walk applies a path from l to r to a dimension.
func walk(path, l, r, dim Value) Value {
	if end, ok := dim.(VEnd); ok {
		if end.One {
			return r
		}
		return l
	}
	v := apply(path, dim)
	if stuck, ok := v.(VApp); ok {
		stuck.Ends = &[2]Value{l, r}
		return stuck
	}
	return v
}

func apply(fn, arg Value) Value {
	if l, ok := fn.(VLoop); ok && len(l.Args) < l.N {
		self := l
		l.Args = append(l.Args[:len(l.Args):len(l.Args)], arg)
		if len(l.Args) < l.N {
			return l
		}
		self.Args = nil
		run := func(f Value) Value {
			f = apply(f, self)
			for _, a := range l.Args {
				f = apply(f, a)
			}
			return f
		}
		// Go round only if it's clear whether to. Otherwise this would never end.
		if _, known := run(l.Cond).(VLit); known && fuel > 0 {
			fuel--
			return run(l.Step)
		}
		return l
	}
	if lam, ok := fn.(VLam); ok {
		return lam.Body(arg)
	}
	return VApp{Fn: fn, Arg: arg}
}

var (
	vInt  = VPrim{Op: "int"}
	vBool = VPrim{Op: "bool"}
)

// choose is if. The branches are thunks, so only what's needed is evaluated.
func choose(cond Value, then, els func() Value) Value {
	if l, ok := cond.(VLit); ok {
		if l.V.(bool) {
			return then()
		}
		return els()
	}
	t, e := then(), els()
	if t, ok := t.(VLit); ok && t.V == true {
		if e, ok := e.(VLit); ok && e.V == false {
			return cond
		}
	}
	return VIf{cond, t, e}
}

// identical reports whether two values are obviously the same.
func identical(x, y Value) bool {
	switch x := x.(type) {
	case VVar:
		y, ok := y.(VVar)
		return ok && x.Level == y.Level
	case VElim:
		y, ok := y.(VElim)
		return ok && x.Field > 0 && x.Field == y.Field && x.D == y.D && identical(x.X, y.X)
	case VPrim:
		y, ok := y.(VPrim)
		if !ok || x.Op != y.Op || len(x.Args) != len(y.Args) {
			return false
		}
		if x.Op == "nil" {
			return true
		}
		for i := range x.Args {
			if !identical(x.Args[i], y.Args[i]) {
				return false
			}
		}
		return true
	case VLit:
		y, ok := y.(VLit)
		return ok && x.V == y.V
	}
	return false
}

// prim evaluates a built-in:
//
//	int  bool  []  *     types
//	nil                  a pointer, with its type
//	len  at              len(xs), xs[i]
//	+  -  *  /  %        arithmetic, which wraps as in Go
//	build                Build(n, f), a new slice
//	type T               the bundle T, see bundle.go
//	<  <=  ==            comparison of ints; the others are written with these
//	same                 == for pointers, and for anything in a contract. For slices,
//	                     a third argument is the type of their elements
//	zero                 the zero value of a type
//	u<  u<=  u/  u%      the same for uints, see numbers.go
//	to T                 an int, cut off to fit in T
//	map  has  get  ...   maps, see maps.go
//	sumFields            SumFields(f, x, ...), see fields.go
//	trusted:X            X, which is only trusted
func prim(op string, args ...Value) Value {
	if op == sumFields {
		return sumOf(args)
	}
	if op == "arith" { // ByArithmetic(a, b), a path between equal ints
		if l, ok := args[0].(VLit); ok {
			if _, ok := args[1].(VLit); ok {
				return VLam{"i", func(Value) Value { return l }}
			}
		}
		return VPrim{Op: op, Args: args}
	}
	if op == "logic" { // ByLogic(b, ...), a path from b to true
		if l, ok := args[0].(VLit); !ok || l.V != true {
			return VPrim{Op: op, Args: args}
		}
		return VLam{"i", func(Value) Value { return VLit{true} }}
	}
	// Build(n, f) is the slice of f(0) up to f(n-1).
	if op == "len" || op == "at" {
		if b, ok := args[0].(VPrim); ok && b.Op == "build" {
			if op == "len" {
				return b.Args[0]
			}
			return apply(b.Args[1], args[1])
		}
	}
	if (op == "len" || op == "at") && len(args) > 0 {
		if v := stringPrim(op, args); v != nil {
			return v
		}
	}
	// So does looking at a slice, or asking something that is only trusted.
	if op == "len" || op == "at" || strings.HasPrefix(op, opaque) {
		for k := range args {
			if c, ok := args[k].(VIf); ok {
				in := func(v Value) func() Value {
					return func() Value {
						inner := append([]Value(nil), args...)
						inner[k] = v
						return prim(op, inner...)
					}
				}
				return choose(c.Cond, in(c.Then), in(c.Else))
			}
		}
	}
	if name, ok := strings.CutPrefix(op, cutTo); ok {
		switch x := args[0].(type) {
		case VIf:
			return choose(x.Cond, func() Value { return prim(op, x.Then) }, func() Value { return prim(op, x.Else) })
		case VLit:
			if n := x.V.(int64); small(n) {
				low, size := limits[name][0], limits[name][1]-limits[name][0]+1
				if n = ((n-low)%size+size)%size + low; small(n) {
					return VLit{n}
				}
			}
		case VPrim:
			if x.Op == op {
				return x
			}
		}
	}
	if v := boundPrim(op, args); v != nil {
		return v
	}
	if v := ifacePrim(op, args); v != nil {
		return v
	}
	if v := mapPrim(op, args); v != nil {
		return v
	}
	if v := floatPrim(op, args); v != nil {
		return v
	}
	if op == "same" && len(args) == 3 { // the last is the type of the elements
		return typedSame(prim("same", args[:2]...), args[2])
	}
	if len(args) != 2 || op == "at" || op == "build" || op == "map" || op == "results" || strings.HasPrefix(op, "type ") || strings.HasPrefix(op, opaque) {
		return VPrim{Op: op, Args: args}
	}
	// An operation on an unfinished if happens inside both branches. This lets
	// the prover look at one branch at a time.
	for k := range args {
		if c, ok := args[k].(VIf); ok {
			in := func(v Value) func() Value {
				return func() Value {
					inner := append([]Value(nil), args...)
					inner[k] = v
					return prim(op, inner...)
				}
			}
			return choose(c.Cond, in(c.Then), in(c.Else))
		}
	}
	if (op == "same" || op == "alike" || op == "==") && identical(args[0], args[1]) {
		return VLit{true}
	}
	lx, ok1 := args[0].(VLit)
	ly, ok2 := args[1].(VLit)
	if op == "same" {
		if ok1 && ok2 {
			return VLit{lx.V == ly.V}
		}
		if v := sameLetters(args[0], args[1]); v != nil {
			return v
		}
		return VPrim{Op: op, Args: args}
	}
	if ok1 && ok2 {
		x, y := lx.V.(int64), ly.V.(int64)
		switch op {
		case "<":
			return VLit{x < y}
		case "<=":
			return VLit{x <= y}
		case "==":
			return VLit{x == y}
		case "u<", "u<=":
			if 0 <= x && small(x) && 0 <= y && small(y) {
				return VLit{x < y || op == "u<=" && x == y}
			}
		}
		// int is 32 bits on some machines, so compute only what is the same
		// on all of them, and leave the rest stuck.
		if small(x) && small(y) {
			if v, ok := bitwise(op, x, y); ok {
				return VLit{v}
			}
			if op == "+" && small(x+y) {
				return VLit{x + y}
			}
			if op == "-" && small(x-y) {
				return VLit{x - y}
			}
			if op == "*" && small(x*y) && (x == 0 || x*y/x == y) {
				return VLit{x * y}
			}
			if signed := op == "/" || op == "%"; y != 0 && (signed || (op == "u/" || op == "u%") && x >= 0 && y > 0) {
				if op[len(op)-1] == '%' {
					return VLit{x % y}
				} else if small(x / y) {
					return VLit{x / y}
				}
			}
		}
	}
	// x - 3 is x + -3, so that the prover has one shape to deal with.
	if ok2 && op == "-" && small(ly.V.(int64)) && small(-ly.V.(int64)) {
		return prim("+", args[0], VLit{-ly.V.(int64)})
	}
	if ok1 && !ok2 && op == "+" {
		return prim("+", args[1], args[0])
	}
	if ok2 && op == "+" && ly.V.(int64) == 0 {
		return args[0]
	}
	// (x + 3) + -1 is x + 2. Wrapping doesn't change that.
	if in, ok := args[0].(VPrim); ok && ok2 && op == "+" && in.Op == "+" {
		if k, ok := in.Args[1].(VLit); ok {
			a, b := k.V.(int64), ly.V.(int64)
			if a+b == 0 {
				return in.Args[0]
			}
			if small(a) && small(b) && small(a+b) {
				return VPrim{Op: "+", Args: []Value{in.Args[0], VLit{a + b}}}
			}
		}
	}
	// Constants move outwards, so that x + (y + 1) and (x + 1) + y are both
	// (x + y) + 1. Wrapping doesn't change that either.
	if op == "+" || op == "-" {
		for k, a := range args {
			in, ok := a.(VPrim)
			if !ok || in.Op != "+" || ok2 {
				continue
			}
			c, ok := in.Args[1].(VLit)
			if !ok || !small(c.V.(int64)) || !small(-c.V.(int64)) {
				continue
			}
			n := c.V.(int64)
			if op == "-" && k == 1 {
				n = -n
			}
			inner := []Value{args[0], args[1]}
			inner[k] = in.Args[0]
			return prim("+", prim(op, inner...), VLit{n})
		}
	}
	return VPrim{Op: op, Args: args}
}

// small reports whether n is an int on every machine that matters, with room to spare for
// adding two of them.
func small(n int64) bool {
	if wide {
		return n > -1<<61 && n < 1<<61
	}
	return n == int64(int32(n))
}

// wide is set if int64 or uint64 is used. Then an int has 64 bits too, and what comes out
// doesn't compile for a machine where it hasn't.
var wide bool

// coe carries a from the type line(from) to the type line(to). It works by
// looking at the shape of the type. This is all of lesson 2's computation.
func coe(line, from, to, a Value) Value {
	// Going nowhere does nothing.
	if sameDim(from, to) {
		return a
	}
	// Which shape is the type? Ask at an unknown point of the line.
	z := unknownDim()
	whole := apply(line, z)
	switch shape := whole.(type) {
	case VConv:
		return coeConv(line, z, shape, from, to, a)

	case VComp:
		return coeJoined(line, z, shape, from, to, a)

	case VPath:
		return coePath(line, from, to, a)

	case VUniv:
		return a // the line is constantly any, and a is itself a type

	case VPi:
		// Moving a function wraps it: bring the argument back to from, call
		// the old function there, and carry its result forward to to.
		at := func(i Value) VPi { return apply(line, i).(VPi) }
		return VLam{shape.Name, func(x Value) Value {
			arg := func(i Value) Value { return x }
			if _, ok := shape.Dom.(VInterval); !ok {
				doms := VLam{"i", func(i Value) Value { return at(i).Dom }}
				arg = func(i Value) Value { return coe(doms, to, i, x) }
			}
			cods := VLam{"i", func(i Value) Value { return at(i).Cod(arg(i)) }}
			return coe(cods, from, to, apply(a, arg(from)))
		}}
	}
	if d, ok := whole.(VData); ok {
		if len(d.Args) == 0 {
			return a // as for int
		}
		if con, ok := a.(VCon); ok && con.C.Dims == 0 { // carry each field along its own type
			out := make([]Value, len(con.Args))
			for k, f := range con.C.Fields {
				typ := VLam{"i", func(i Value) Value { return eval(apply(line, i).(VData).Args, f) }}
				out[k] = coe(typ, from, to, con.Args[k])
			}
			return VCon{C: con.C, Args: out, Params: apply(line, to).(VData).Args}
		}
		if movable(d.D) { // a struct is known by its fields, even if it isn't written out
			out := make([]Value, len(d.D.Names))
			for k, f := range d.D.Cons[0].Fields {
				typ := VLam{"i", func(i Value) Value { return eval(apply(line, i).(VData).Args, f) }}
				out[k] = coe(typ, from, to, structField(d.D, apply(line, from).(VData).Args, k, a))
			}
			return VCon{C: d.D.Cons[0], Args: out, Params: apply(line, to).(VData).Args}
		}
	}
	if p, ok := whole.(VPrim); ok && p.Op == "[]" { // a slice is known by its length and its elements
		elem := VLam{"i", func(i Value) Value { return apply(line, i).(VPrim).Args[0] }}
		return prim("build", prim("len", a), VLam{"k", func(k Value) Value { return coe(elem, from, to, prim("at", a, k)) }})
	}
	if p, ok := whole.(VPrim); ok && len(p.Args) == 0 {
		return a // int and bool are the same type all along the line
	}
	// An unknown type, a slice, or an unknown value of a data type: stay stuck.
	return VCoe{line, from, to, a}
}

func sameDim(a, b Value) bool {
	if a, ok := a.(VEnd); ok {
		b, ok := b.(VEnd)
		return ok && a.One == b.One
	}
	return equal(0, a, b) // two variables
}

// unknownDim returns a dimension different from every other. Its negative
// level can't clash with a variable in scope, and coe never lets it escape.
func unknownDim() VVar {
	unknowns++
	return VVar{-unknowns, "i"}
}

var unknowns int

func equalAll(level int, a, b []Value) bool {
	for i := range a {
		if !equal(level, a[i], b[i]) {
			return false
		}
	}
	return len(a) == len(b)
}

// equal decides definitional equality of two values of the same type.
// level is the number of variables in scope, used to invent fresh ones.
func equal(level int, a, b Value) bool {
	// The prover asks this all the time, and mostly about variables and their fields.
	for {
		if x, ok := a.(VVar); ok {
			switch y := b.(type) {
			case VVar:
				return x.Level == y.Level
			case VElim:
				return false
			}
			break
		}
		x, ok := a.(VElim)
		if !ok {
			break
		}
		if _, ok := b.(VVar); ok {
			return false
		}
		y, ok := b.(VElim)
		if !ok || x.Field == 0 || y.Field == 0 {
			break
		}
		if x.Field != y.Field || x.D != y.D {
			return false
		}
		a, b = x.X, y.X
	}
	// Eta: a function (or path) equals g if they agree on a fresh argument.
	_, la := a.(VLam)
	_, lb := b.(VLam)
	if la || lb {
		x := VVar{level, "x"}
		return equal(level+1, apply(a, x), apply(b, x))
	}
	// Eta for slices: they are equal if their lengths and their elements are.
	pa, _ := a.(VPrim)
	pb, _ := b.(VPrim)
	if isTable(pa) || isTable(pb) {
		return equalMaps(level, a, b)
	}
	if pa.Op == "build" || pb.Op == "build" {
		i := VVar{level, "i"}
		return equal(level, prim("len", a), prim("len", b)) && equal(level+1, prim("at", a, i), prim("at", b, i))
	}
	if in, ok := a.(VIn); ok {
		return equalIn(level, in, b)
	}
	if in, ok := b.(VIn); ok {
		return equalIn(level, in, a)
	}
	// Eta for structs.
	ca, _ := a.(VCon)
	cb, _ := b.(VCon)
	if ca.C == nil {
		ca = cb
	}
	if ca.C != nil && ca.C.D.Struct {
		for i := range ca.C.Fields {
			if !equal(level, structField(ca.C.D, ca.Params, i, a), structField(ca.C.D, ca.Params, i, b)) {
				return false
			}
		}
		return true
	}
	// Eta for bundles.
	r, ok := a.(VRecord)
	if !ok {
		r, ok = b.(VRecord)
	}
	if ok {
		for _, n := range r.Names {
			if !equal(level, proj(a, n), proj(b, n)) {
				return false
			}
		}
		return true
	}
	switch a := a.(type) {
	case VConv:
		b, ok := b.(VConv)
		return ok && equalConv(level, a, b)
	case VOut:
		b, ok := b.(VOut)
		return ok && equal(level, a.Dim, b.Dim) && equal(level, a.X, b.X)
	case VProj:
		b, ok := b.(VProj)
		return ok && a.Name == b.Name && equal(level, a.X, b.X)
	case VUniv:
		b, ok := b.(VUniv)
		return ok && a == b
	case VInterval:
		_, ok := b.(VInterval)
		return ok
	case VEnd:
		b, ok := b.(VEnd)
		return ok && a.One == b.One
	case VVar:
		b, ok := b.(VVar)
		return ok && a.Level == b.Level
	case VApp:
		b, ok := b.(VApp)
		return ok && equal(level, a.Fn, b.Fn) && equal(level, a.Arg, b.Arg)
	case VLit:
		b, ok := b.(VLit)
		return ok && a.V == b.V
	case VPrim:
		b, ok := b.(VPrim)
		if !ok || a.Op != b.Op || len(a.Args) != len(b.Args) {
			return false
		}
		for i := range a.Args {
			if !equal(level, a.Args[i], b.Args[i]) {
				return false
			}
		}
		return true
	case VData:
		b, ok := b.(VData)
		return ok && a.D == b.D && equalAll(level, a.Args, b.Args)
	case VCon:
		b, ok := b.(VCon)
		return ok && a.C == b.C && equalAll(level, a.Args, b.Args) && equalAll(level, a.Dims, b.Dims)
	case VComp:
		b, ok := b.(VComp)
		return ok && equalComp(level, a, b)
	case VElim:
		b, ok := b.(VElim)
		if ok && a.Field > 0 && b.Field > 0 {
			return a.D == b.D && a.Field == b.Field && equal(level, a.X, b.X)
		}
		return ok && a.D == b.D && equal(level, a.X, b.X) &&
			equalAll(level, a.Cases, b.Cases) && equal(level, a.Motive, b.Motive)
	case VLoop:
		b, ok := b.(VLoop)
		if !ok || a.N != b.N || len(a.Args) != len(b.Args) {
			return false
		}
		for i := range a.Args {
			if !equal(level, a.Args[i], b.Args[i]) {
				return false
			}
		}
		return equal(level, a.Step, b.Step)
	case VIf:
		b, ok := b.(VIf)
		return ok && equal(level, a.Cond, b.Cond) && equal(level, a.Then, b.Then) && equal(level, a.Else, b.Else)
	case VCoe:
		b, ok := b.(VCoe)
		return ok && equal(level, a.Line, b.Line) && equal(level, a.From, b.From) &&
			equal(level, a.To, b.To) && equal(level, a.Arg, b.Arg)
	case VPi:
		b, ok := b.(VPi)
		x := VVar{level, a.Name}
		return ok && equal(level, a.Dom, b.Dom) && equal(level+1, a.Cod(x), b.Cod(x))
	case VPath:
		b, ok := b.(VPath)
		return ok && equal(level, a.Type, b.Type) && equal(level, a.L, b.L) && equal(level, a.R, b.R)
	}
	panic(fmt.Sprintf("equal: %T", a))
}
