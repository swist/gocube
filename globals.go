package main

// globals.go: the variables of a package that change.
//
//	checked var visits int
//
//	checked func count() preserves owns(&visits) { visits++ }
//
// The word checked says that funcs may write to it. So it's memory like any other, and &visits
// is the pointer to it: a func that uses it says so in its contract. When the program starts,
// main has all of them, with what they start with.
//
// If it has a mutex, then nobody owns it, and everybody may lock it.
//
// To the rest of the checker, the name is the pointer, and each use of it goes through that.

import (
	"go/token"
	"reflect"
)

// global is such a variable.
type global struct {
	name string
	cell
}

// throughPointers turns each use of such a variable into one through a pointer.
func (ck *Checker) throughPointers(decls []*Decl) {
	b := &boxer{ck: ck, vars: map[*Ident]*boxVar{}, global: map[*boxVar]bool{}}
	b.open()
	for _, d := range decls {
		if d.Changes {
			b.global[b.declare(d.Name, d.At)] = true
		}
	}
	if len(b.global) == 0 {
		return
	}
	for _, d := range decls {
		if d.Std || d.Changes {
			continue
		}
		b.open()
		for _, ps := range [][]Param{d.TParams, d.Params, d.Results} {
			for _, p := range ps {
				b.declare(p.Name, d.At)
			}
		}
		of := reflect.ValueOf(d).Elem()
		b.fields(of.FieldByName("Requires"))
		b.fields(of.FieldByName("Ensures"))
		if d.X != nil {
			b.expr(&d.X)
		}
		b.open()
		if d.Body != nil {
			b.list(&d.Body.List)
		}
		b.shut(2)
	}
	for v := range b.global {
		for _, use := range v.uses {
			use()
		}
		v.replaced = len(v.uses)
	}
	for _, f := range b.later {
		f()
	}
	for v := range b.global { // those are new
		for _, use := range v.uses[v.replaced:] {
			use()
		}
	}
}

// changing is a variable of this kind, which starts with v.
func (ck *Checker) changing(d *Decl, v, ty Value) {
	ptr := VPrim{Op: opaque + "&" + d.Name}
	ck.Globals[d.Name] = &Global{Decl: d, Type: prim("*", ty), Val: ptr}
	ck.Axioms = append(ck.Axioms, Fact{V: prim("same", ptr, null(prim("*", ty))), Is: false})
	if hasMutex(ty) {
		ck.Everybody = append(ck.Everybody, share{ptr, ty, nil})
		return
	}
	ck.Cells++
	ck.Changing = append(ck.Changing, global{d.Name, cell{Ptr: ptr, Val: v, Type: ty, ID: ck.Cells}})
}

// starts says what main has when the program starts.
func (c Ctx) starts(d *Decl) Ctx {
	if d.Method || d.Name != "main" && d.Name != "init" {
		return c
	}
	if len(d.Requires) > 0 {
		fail(d.Requires[0].Pos(), "nobody calls %s, so nobody can prove what it requires", d.Name)
	}
	if d.Name == "main" {
		for _, g := range c.Changing {
			c = c.hold(g.cell)
		}
	}
	return c
}

// onlyStarts refuses calls of main, which would get all variables a second time.
func (c Ctx) onlyStarts(at token.Pos, d *Decl) {
	if d.Name == "main" && len(c.Changing) > 0 {
		fail(at, "main has the variables of the package when the program starts, so it can't be called")
	}
}
