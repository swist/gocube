package main

// infer.go: works out type arguments that were left out, so that you can write
// M.Map(change, box) instead of M.Map[A, B](change, box).
//
// Each missing type starts as an unknown. Comparing the type of each argument
// with the type of its parameter settles the unknowns. If some are left, the
// type that's needed from the whole call may settle them, as in Lean.
//
// Nothing here has to be trusted. In a proof, the call is checked as if the
// answers had been written out. In a pure func they really are written out: they
// go into the source, which is then checked again. So the Go that comes out is
// explicit too, and can't depend on Go making the same guess.

import (
	"go/token"
	"maps"
	"reflect"
	"slices"
	"strings"
)

type argument struct {
	Expr
	bracket bool
	// If it has been checked already:
	term Term
	typ  Value
}

// arg checks an argument against the type of its parameter.
func (c Ctx) arg(a argument, want Value) Term {
	if a.term == nil {
		return c.check(a.Expr, want)
	}
	return c.fitTo(a.Expr, a.term, a.typ, want)
}

// fits fails unless a value of type got will do where want is needed.
func (c Ctx) fits(e Expr, got, want Value) {
	gu, ok1 := got.(VUniv)
	wu, ok2 := want.(VUniv)
	if ok1 && ok2 && gu.Level <= wu.Level {
		return // a small type is also a large one
	}
	if isChan(got) && isChan(want) && got.(VPrim).Op == "chan" {
		got = prim(want.(VPrim).Op, got.(VPrim).Args[0]) // it can be used for one direction only
	}
	if !equal(c.level(), got, want) {
		fail(e.Pos(), "type mismatch\n    have  %s\n    want  %s", c.show(got), c.show(want))
	}
}

// ---- Unknowns

// An unknown is a variable far outside any scope.
const outside = -1 << 30

func fresh() VVar {
	v := unknownDim()
	return VVar{outside + v.Level, "?"}
}

// inScope reports whether a term has neither unknowns nor variables that unify
// made up.
func inScope(t any) bool {
	var visit func(v reflect.Value) bool
	visit = func(v reflect.Value) bool {
		switch v.Kind() {
		case reflect.Interface:
			return v.IsNil() || visit(v.Elem())
		case reflect.Slice:
			for i := range v.Len() {
				if !visit(v.Index(i)) {
					return false
				}
			}
		case reflect.Struct:
			if x, ok := v.Interface().(TVar); ok {
				return x.Ix < -outside
			}
			if _, ok := v.Interface().(TRef); ok {
				return true // closed
			}
			for i := range v.NumField() {
				if !visit(v.Field(i)) {
					return false
				}
			}
		}
		return true // a pointer leads to a finished declaration
	}
	return t == nil || visit(reflect.ValueOf(t))
}

// smallType reports whether v, which is a type, is one that any includes. Without
// this check, any itself could be used as an A any.
func smallType(v Value) bool {
	switch v := v.(type) {
	case VUniv, VInterval:
		return false
	case VPrim:
		return !strings.HasPrefix(v.Op, "type ")
	case VData:
		return v.D.Mutex == "" // or a generic func could copy the mutex
	case VPath:
		return smallType(v.Type)
	case VPi:
		_, dim := v.Dom.(VInterval)
		return (dim || smallType(v.Dom)) && smallType(v.Cod(fresh()))
	case VIf:
		return smallType(v.Then) && smallType(v.Else)
	}
	return true
}

type unknownType struct {
	v      VVar
	answer Value // nil: not known yet
}

type unknownTypes []unknownType

func (us unknownTypes) solved() bool {
	for _, u := range us {
		if u.answer == nil {
			return false
		}
	}
	return true
}

// into gives a generic type its missing arguments, as far as they are known.
func (us unknownTypes) into(ty Value) Value {
	for _, u := range us {
		a := u.answer
		if a == nil {
			a = u.v
		}
		ty = ty.(VPi).Cod(a)
	}
	return ty
}

// unify looks for answers that make pattern equal to v. It doesn't complain if
// there are none: the check that follows will.
func (c Ctx) unify(us unknownTypes, pattern, v Value) {
	all := func(ps, vs []Value) {
		if len(ps) == len(vs) {
			for i := range ps {
				c.unify(us, ps[i], vs[i])
			}
		}
	}
	switch p := pattern.(type) {
	case VVar:
		for i := range us {
			if us[i].v.Level == p.Level && us[i].answer == nil && smallType(v) && inScope(c.quote(v)) {
				us[i].answer = v
			}
		}
	case VPrim:
		if v, ok := v.(VPrim); ok && (v.Op == p.Op || isChan(p) && v.Op == "chan" || isPointer(p) && isPointer(v)) {
			all(p.Args, v.Args)
		}
	case VData:
		if v, ok := v.(VData); ok && v.D == p.D {
			all(p.Args, v.Args)
		}
	case VCon:
		if v, ok := v.(VCon); ok && v.C == p.C {
			all(p.Args, v.Args)
		}
	case VApp:
		if v, ok := v.(VApp); ok {
			all([]Value{p.Fn, p.Arg}, []Value{v.Fn, v.Arg})
		}
	case VPath:
		if v, ok := v.(VPath); ok {
			all([]Value{p.Type, p.L, p.R}, []Value{v.Type, v.L, v.R})
		}
	case VPi:
		if v, ok := v.(VPi); ok {
			x := fresh()
			all([]Value{p.Dom, p.Cod(x)}, []Value{v.Dom, v.Cod(x)})
		}
	case VLam:
		x := fresh()
		c.unify(us, p.Body(x), apply(v, x))
	}
}

// ---- Calls

// generic reports whether a function's first parameter is a type. The generic
// types themselves don't count, because F(A) is a type and not a call.
func generic(ty Value) bool {
	pi, ok := ty.(VPi)
	if !ok || !isAny(pi.Dom) {
		return false
	}
	for ok {
		ty = pi.Cod(fresh())
		pi, ok = ty.(VPi)
	}
	_, isType := ty.(VUniv)
	return !isType
}

func isAny(v Value) bool {
	u, ok := v.(VUniv)
	return ok && u.Level == 0
}

// try runs f, and returns the Error that stopped it, if any.
func try(f func()) (failed *Error) {
	defer func() {
		if r := recover(); r != nil {
			var ok bool
			if failed, ok = r.(*Error); !ok {
				panic(r)
			}
		}
	}()
	f()
	return nil
}

// complete adds the missing type arguments of a call of head, which has type ty.
// need is the type wanted from the call, or nil.
func (c Ctx) complete(e *Call, head Expr, ty Value, args []argument, need Value) []argument {
	given := 0
	for given < len(args) && args[given].bracket {
		given++
	}
	if given == len(args) && e.Bracket {
		return args // no call yet, just F[A]
	}
	for i := range given {
		pi, ok := ty.(VPi)
		if !ok {
			return args // the brackets are an index
		}
		if args[i].term == nil {
			args[i].term, args[i].typ = c.check(args[i].Expr, pi.Dom), pi.Dom
		}
		ty = pi.Cod(eval(c.Env, args[i].term))
	}
	if !generic(ty) {
		if id, ok := head.(*Ident); ok && c.lookup(id.Name) < 0 && c.Globals[id.Name] != nil && given < len(c.Globals[id.Name].Kinds) && !e.Bracket {
			if pi, ok := ty.(VPi); ok && generic(VPi{"", VUniv{Level: 0}, func(Value) Value { return ty }}) {
				fail(e.Pos(), "%s needs its argument %s in [ ]: only ordinary types can be left out", id.Name, pi.Name)
			}
		}
		return args
	}
	base, rest := ty, args[given:]
	var us unknownTypes
	for generic(ty) {
		us = append(us, unknownType{v: fresh()})
		ty = ty.(VPi).Cod(us[len(us)-1].v)
	}

	vals := make([]Value, len(rest))
	for i := range vals {
		vals[i] = fresh()
	}
	// after gives the function's type once it has its first k arguments.
	after := func(k int) Value {
		ty := us.into(base)
		for _, v := range vals[:k] {
			pi, ok := ty.(VPi)
			if !ok {
				return nil
			}
			ty = pi.Cod(v)
		}
		return ty
	}
	// round goes over the arguments that aren't checked yet. The type of some
	// can only be found after others, such as that of None().
	// An error is kept, and not tried again until the type is known: that would
	// take twice as long for each level of nesting.
	errs := make([]*Error, len(rest))
	checked := make([]bool, len(rest))
	round := func() (progress bool) {
		for i := range rest {
			a := &rest[i]
			pi, ok := after(i).(VPi)
			if ok && a.term != nil && !checked[i] { // that was done before
				checked[i], progress = true, true
				vals[i] = eval(c.Env, a.term)
				c.unify(us, pi.Dom, a.typ)
			}
			if !ok || a.term != nil {
				continue
			}
			checked[i] = true
			if inScope(c.quote(pi.Dom)) {
				a.term, a.typ = c.check(a.Expr, pi.Dom), pi.Dom
			} else {
				var t Term
				var got Value
				_, isPath := pi.Dom.(VPath)
				if _, isFunc := a.Expr.(*FuncLit); isPath && isFunc {
					continue // its ends can only be checked once they are known
				}
				if errs[i] != nil {
					continue
				}
				if errs[i] = try(func() {
					t, got = c.infer(a.Expr)
					t, got = c.instantiate(a.Expr, t, got, pi.Dom)
				}); errs[i] != nil || generic(got) {
					continue
				}
				a.term, a.typ = t, got
				c.unify(us, pi.Dom, got)
			}
			vals[i] = eval(c.Env, a.term)
			progress = true
		}
		return progress
	}
	for round() {
	}
	if result := after(len(rest)); !us.solved() && result != nil && need != nil {
		c.unify(us, result, need)
		for round() {
		}
	}
	if !us.solved() {
		for _, err := range errs {
			if err != nil {
				panic(err)
			}
		}
		fail(e.Pos(), "can't work out the type arguments of %s here, so write them in [ ]", c.name(head))
	}
	c.writeOut(e, head, us, given)
	out := slices.Clone(args[:given])
	for _, u := range us {
		out = append(out, argument{Expr: head, bracket: true, term: c.quote(u.answer), typ: VUniv{Level: 0}})
	}
	return append(out, rest...)
}

func (c Ctx) isSelf(head Expr) bool {
	id, ok := head.(*Ident)
	return ok && c.Self != nil && id.Name == c.Self.Name && c.lookup(id.Name) < 0
}

// ownTypes completes a recursive call. Its types must be the same anyway.
func (c Ctx) ownTypes(head Expr, args []argument) []argument {
	if len(args) == 0 || args[0].bracket || c.Self.Types == 0 {
		return args
	}
	var us unknownTypes
	var out []argument
	for i := range c.Self.Types {
		v := VVar{i, c.Locals[i].Name}
		us = append(us, unknownType{answer: v})
		out = append(out, argument{Expr: &Ident{At: head.Pos(), Name: v.Name}, bracket: true})
	}
	c.writeOut(head, head, us, 0)
	return append(out, args...)
}

func (c Ctx) name(head Expr) string {
	switch h := head.(type) {
	case *Ident:
		return h.Name
	case *Sel:
		return c.name(h.X) + "." + h.Name
	}
	return "this function"
}

// instantiate turns a generic function into the one that's needed, as when
// Identity is used as a func(int) int.
func (c Ctx) instantiate(e Expr, t Term, got, want Value) (Term, Value) {
	if _, ok := want.(VPi); !ok || !generic(got) || generic(want) {
		return t, got
	}
	head, given := e, 0
	if call, ok := e.(*Call); ok {
		if !call.Bracket {
			return t, got
		}
		head, given = call.Fn, len(call.Args)
	}
	base := got
	var us unknownTypes
	for generic(got) {
		us = append(us, unknownType{v: fresh()})
		got = got.(VPi).Cod(us[len(us)-1].v)
	}
	if c.unify(us, got, want); !us.solved() {
		return t, base
	}
	c.writeOut(e, head, us, given)
	ty := base
	for _, u := range us {
		pi := ty.(VPi)
		c.fulfilsBound(e.Pos(), u.answer, pi.Dom.(VUniv).Bound)
		t, ty = TApp{t, c.quote(u.answer)}, pi.Cod(u.answer)
	}
	return t, us.into(base)
}

// ---- Writing the answers into the source

// writeOut notes the answers for a pure func. given is how many arguments are
// already there in [ ].
func (c Ctx) writeOut(e, head Expr, us unknownTypes, given int) {
	if !c.Pure || c.Spec || c.Again {
		return // this isn't kept
	}
	if id, ok := head.(*Ident); ok && c.lookup(id.Name) < 0 && c.Globals[id.Name] != nil {
		if d := c.Globals[id.Name].Decl; d != nil && (d.Kind == "trusted" || d.Method) {
			return // it may have no type parameters in Go, as sort.Slice, and the receiver of a method says it
		}
	}
	var texts []string
	for _, u := range us {
		s, ok := c.typeText(u.answer)
		if !ok {
			fail(e.Pos(), "write the type arguments of %s in [ ] here: one of them is %s, which can't be written out for you", c.name(head), c.show(u.answer))
		}
		texts = append(texts, s)
	}
	text := strings.Join(texts, ", ")
	if given == 0 {
		c.Missing[after(head)] = "[" + text + "]"
		return
	}
	for {
		call, ok := e.(*Call)
		if !ok {
			return
		}
		if call.Bracket && call.Fn == head {
			c.Missing[call.End] = ", " + text
			return
		}
		e = call.Fn
	}
}

// after gives the position just behind a name, or behind X.Name.
func after(head Expr) token.Pos {
	switch h := head.(type) {
	case *Ident:
		return h.At + token.Pos(len(h.Name))
	case *Sel:
		return h.At + token.Pos(len(h.Name))
	}
	fail(head.Pos(), "write the type arguments of this function in [ ]")
	return 0
}

// typeText writes a type as source code.
func (c Ctx) typeText(v Value) (string, bool) {
	args := func(name string, vs []Value) (string, bool) {
		var texts []string
		for _, v := range vs {
			s, ok := c.typeText(v)
			if !ok {
				return "", false
			}
			texts = append(texts, s)
		}
		if len(texts) == 0 {
			return name, true
		}
		return name + "[" + strings.Join(texts, ", ") + "]", true
	}
	switch v := v.(type) {
	case VVar:
		return v.Name, v.Level >= 0 && c.lookup(v.Name) == v.Level
	case VPrim:
		if v.Name != "" {
			return v.Name, c.lookup(v.Name) < 0
		}
		if v.Op == "array" {
			s, ok := c.typeText(v.Args[0])
			return "[" + c.show(v.Args[1]) + "]" + s, ok
		}
		if v.Op == "[]" {
			s, ok := c.typeText(v.Args[0])
			return "[]" + s, ok
		}
		if v.Op == "map" {
			k, ok1 := c.typeText(v.Args[0])
			s, ok2 := c.typeText(v.Args[1])
			return "map[" + k + "]" + s, ok1 && ok2
		}
		if isPointer(v) {
			s, ok := c.typeText(v.Args[0])
			return "*" + s, ok
		}
		if isChan(v) {
			s, ok := c.typeText(v.Args[0])
			return v.Op + " (" + s + ")", ok
		}
		if isIface(v) {
			return ifaceName(v), c.lookup(ifaceName(v)) < 0
		}
		if name, ok := strings.CutPrefix(v.Op, opaque); ok && len(v.Args) == 0 {
			return name, true
		}
		return v.Op, (isNum(v) || v.Op == "bool" || v.Op == "string" || isFloat(v) || isComplex(v) || v.Op == "error" || v.Op == emptyStruct.Op) && c.lookup(v.Op) < 0
	case VData:
		if c.lookup(v.D.Name) >= 0 {
			return "", false
		}
		return args(v.D.Name, v.Args)
	case VApp: // F[A], or F[A, B]
		var vs []Value
		var head Value = v
		for a, ok := head.(VApp); ok; a, ok = head.(VApp) {
			vs, head = append([]Value{a.Arg}, vs...), a.Fn
		}
		if _, ok := head.(VVar); !ok {
			return "", false
		}
		name, ok := c.typeText(head)
		if !ok {
			return "", false
		}
		return args(name, vs)
	case VPi:
		dom, ok1 := c.typeText(v.Dom)
		cod, ok2 := c.typeText(v.Cod(fresh()))
		return "func(" + dom + ") " + cod, ok1 && ok2
	}
	return "", false
}

// fillIn adds what was missing to the source. It never adds a line.
func fillIn(file *token.File, src []byte, missing map[token.Pos]string) []byte {
	var out []byte
	at := 0
	for _, pos := range slices.Sorted(maps.Keys(missing)) {
		to := file.Offset(pos)
		out = append(append(out, src[at:to]...), missing[pos]...)
		at = to
	}
	return append(out, src[at:]...)
}
