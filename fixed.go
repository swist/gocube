package main

// fixed.go: pointers in a struct that nobody ever writes through.
//
//	pure type Spec struct { Image string; Replicas *int32 }
//		requires Replicas == nil || frozen(Replicas)
//
// Such a field is as good as a value that may be missing. It can be copied from one struct to
// another, it can be in a struct in a slice in a struct, and nobody has to say who owns it.
// To change it, one gives the field another pointer.
//
// Its type is written *int32, but the checker keeps it apart from other pointers. An ordinary
// pointer that is stored there is frozen from then on. The other way around, whoever gets one
// may only read it.
//
// The same goes for an interface whose methods say who may use what is in it. With
// requires Object != nil && frozen(Object), only the methods that read can be called.

import (
	"go/token"
	"slices"
	"strings"
)

const fixedPtr = "*fixed"

// isFixed reports whether nobody ever writes to what a value of this type points to.
func isFixed(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && (p.Op == fixedPtr || strings.HasPrefix(p.Op, ifacePrefix) && len(p.Args) == 1)
}

// loose is the ordinary type for the same Go type.
func loose(ty Value) Value {
	if p, ok := ty.(VPrim); ok && isFixed(ty) {
		if p.Op == fixedPtr {
			return prim("*", p.Args[0])
		}
		return VPrim{Op: p.Op}
	}
	return ty
}

// fix is the opposite, for a type as a term.
func fix(t Term) Term {
	p := t.(TPrim)
	if p.Op == "*" {
		return TPrim{Op: fixedPtr, Args: p.Args}
	}
	return TPrim{Op: p.Op, Args: []Term{TLit{true}}}
}

// canFix reports whether a field of this type can be fixed.
func (c Ctx) canFix(ty Value) bool {
	if isPointer(ty) {
		return !hasMutex(ty.(VPrim).Args[0])
	}
	return isIface(ty) && !c.isFree(ifaceName(ty))
}

// fixes finds x == nil || frozen(x), or frozen(x), for a field x.
func fixes(e Expr) (field string, nilToo bool) {
	if b, ok := e.(*Binary); ok && b.Op == token.LOR {
		is, ok := b.L.(*Binary)
		if !ok || is.Op != token.EQL {
			return "", false
		}
		x, ok1 := is.L.(*Ident)
		n, ok2 := is.R.(*Ident)
		if f, _ := fixes(b.R); ok1 && ok2 && n.Name == "nil" && f == x.Name && f != "" {
			return f, true
		}
		return "", false
	}
	call, ok := e.(*Call)
	if !ok || call.Bracket || len(call.Args) != 1 {
		return "", false
	}
	f, ok1 := call.Fn.(*Ident)
	x, ok2 := call.Args[0].(*Ident)
	if ok1 && ok2 && f.Name == "frozen" {
		return x.Name, false
	}
	return "", false
}

// Fixed is *T for a pointer that nobody writes through.
type Fixed struct{ X *Deref }

func (e *Fixed) Pos() token.Pos { return e.X.At }

// fixElems looks for  every(xs, func(i int, p *T) bool { return frozen(p) })  in a contract.
// Then the type of xs is a slice of fixed pointers. The same goes for a map.
func (d *Decl) fixElems() {
	for _, list := range []*[]Expr{&d.Requires, &d.Ensures} {
		es := conjuncts(*list)
		found := false
		for i, e := range es {
			if b, ok := e.(*Binary); ok && b.Op == token.LOR {
				if x := d.fixElem(b.R); x != nil {
					es[i], found = &Binary{b.At, b.Op, b.L, x}, true
				}
			} else if x := d.fixElem(e); x != nil {
				es[i], found = x, true
			}
		}
		if found {
			*list = es
		}
	}
}

func (d *Decl) fixElem(e Expr) Expr {
	call, ok := e.(*Call)
	if !ok || !isIdent(call.Fn, "every") || len(call.Args) != 2 {
		return nil
	}
	xs, ok1 := call.Args[0].(*Ident)
	f, ok2 := call.Args[1].(*FuncLit)
	if !ok1 || !ok2 || len(f.Type.Params) != 2 || len(f.Body.List) != 1 {
		return nil
	}
	ret, ok := f.Body.List[0].(*Return)
	ptr, isPtr := f.Type.Params[1].Type.(*Deref)
	if !ok || !isPtr || ret.X == nil {
		return nil
	}
	var rest Expr = &Known{ret.At, VLit{true}, vBool}
	found := false
	for _, k := range conjuncts([]Expr{ret.X}) {
		if x, nilToo := fixes(k); x == f.Type.Params[1].Name {
			found = true
			if nilToo {
				continue
			}
			k = &Binary{k.Pos(), token.NEQ, k.(*Call).Args[0], &Ident{At: k.Pos(), Name: "nil"}}
		}
		rest = &Binary{k.Pos(), token.LAND, rest, k}
	}
	if !found {
		return nil
	}
	fixed := func(t Expr) Expr {
		switch t := t.(type) {
		case *Slice:
			if p, ok := t.Elem.(*Deref); ok {
				return &Slice{At: t.At, Elem: &Fixed{p}}
			}
		case *MapType:
			if p, ok := t.Elem.(*Deref); ok {
				return &MapType{At: t.At, Key: t.Key, Elem: &Fixed{p}}
			}
		}
		return t
	}
	names := resultNames(d)
	d.Params, d.Results = slices.Clone(d.Params), slices.Clone(d.Results)
	for i, p := range d.Params {
		if p.Name == xs.Name {
			d.Params[i].Type = fixed(p.Type)
		}
	}
	for i := range d.Results {
		if names[i] == xs.Name {
			d.Results[i].Type = fixed(d.Results[i].Type)
		}
	}
	lit := *f
	lit.Type = &FuncType{}
	*lit.Type = *f.Type
	lit.Type.Params = slices.Clone(f.Type.Params)
	lit.Type.Params[1].Type = &Fixed{ptr}
	lit.Body = &Block{End: f.Body.End, List: []Stmt{&Return{At: ret.At, X: rest}}}
	return &Call{Fn: call.Fn, Args: []Expr{xs, &lit}, End: call.End}
}

// readFixed is what a fixed pointer p points to. x is how it was written.
func (c Ctx) readFixed(at token.Pos, p, ty Value) Value {
	c.mustProve(at, "that this pointer isn't nil", negate(prim("same", p, null(ty))))
	v := frozenValue(p)
	if r := inRange(ty.(VPrim).Args[0], v); r != nil && !slices.ContainsFunc(*c.Learned, func(f Fact) bool { return equal(c.level(), f.V, r) }) {
		*c.Learned = append(*c.Learned, Fact{V: r, Is: true})
	}
	return v
}

// fixedTo is fits for a type that is fixed on one side.
func (c Ctx) fixedTo(e Expr, v, got, want Value) (Value, Value) {
	switch {
	case !isPointer(got) && !isIface(got) || isFixed(got) == isFixed(want):
		return got, want
	case isFixed(want):
		if !c.Spec && !c.proves(prim("same", v, null(got))) {
			var elem Value = inside
			if isPointer(got) {
				elem = got.(VPrim).Args[0]
			}
			if isIface(want) && isPointer(got) {
				return got, loose(want) // toIface does it
			}
			c.givesAway(given{at: e.Pos(), ptr: v, elem: elem, where: "a field that says frozen(...)"})
		}
	case isIface(want) && isPointer(got):
	case !c.Spec && c.Gave != nil:
		var elem Value = inside
		if isPointer(got) {
			elem = got.(VPrim).Args[0]
		}
		*c.Gave = append(*c.Gave, given{at: e.Pos(), ptr: v, elem: elem, fixed: true})
	}
	return loose(got), loose(want)
}

// holdFixed makes what a fixed pointer points to one of the things that are held.
func (c Ctx) holdFixed(ptr, elem Value) Ctx {
	if c.find(ptr) >= 0 {
		return c
	}
	null := prim("nil", elem)
	if equal(c.level(), elem, inside) {
		null = prim("nil", vAny)
	}
	return c.hold(cell{Ptr: ptr, Val: frozenValue(ptr), Type: elem, Read: true, Frozen: true, Unless: prim("same", ptr, null)})
}

func (c Ctx) noFixedWrite(at token.Pos, p Value) {
	fail(at, "can't write through %s, because it's from a field that says frozen(...), and others may have the same pointer. Give the field a new one instead, as in  n := ...; x.F = &n", c.show(p))
}

func (c Ctx) sinceLine(at token.Pos) string {
	if s := c.onLine(at); s != "" {
		return strings.Replace(s, " on", " since", 1)
	}
	return ""
}
