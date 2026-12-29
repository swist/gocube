package main

// methodvalue.go: x.M without a call, as in Complete(r.Reconcile).
//
// Go works out x right there, and keeps it. So f := x.M is
//
//	y := x
//	f := func(...) ... { return y.M(...) }
//
// where y is &x if M needs a pointer and x is none.

import (
	"fmt"
	"reflect"
	"slices"
)

// methodValues writes out the x.M in a statement. It returns the y := x that go before it.
func (c Ctx) methodValues(s Stmt) (before []Stmt) {
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface:
			if v.IsNil() {
				return
			}
			if sel, ok := v.Interface().(*Sel); ok && v.CanSet() {
				if y, lit := c.methodValue(sel); lit != nil {
					before = append(before, y)
					v.Set(reflect.ValueOf(lit))
					return
				}
			}
			walk(v.Elem())
		case reflect.Pointer:
			if v.IsNil() || v.Elem().Kind() != reflect.Struct {
				return
			}
			switch v.Interface().(type) {
			case *FuncLit, *Routine, *Known:
				return
			case *Return, *Assign, *Store, *Go, *Defer, *Do, Expr:
			default: // it has statements of its own, or is erased
				return
			}
			switch x := v.Interface().(type) {
			case *Call:
				if sel, ok := x.Fn.(*Sel); ok { // a call, and not a value
					walk(reflect.ValueOf(&sel.X).Elem())
				} else {
					walk(reflect.ValueOf(&x.Fn).Elem())
				}
				walk(reflect.ValueOf(x.Args))
				return
			}
			walk(v.Elem())
		case reflect.Slice:
			for i := range v.Len() {
				walk(v.Index(i))
			}
		case reflect.Struct:
			for i := range v.NumField() {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		}
	}
	walk(reflect.ValueOf(s))
	if before != nil {
		if c.Methods == nil {
			c.Methods = map[Stmt][]Stmt{}
		}
		c.Methods[s] = before
		return before
	}
	// After an if, a statement is looked at once for each way to get there.
	before = c.Methods[s]
	if len(before) > 0 {
		y := before[0].(*Assign).Names[0].Name
		if slices.ContainsFunc(c.Locals, func(l Local) bool { return l.Name == y && !l.Hidden }) {
			return nil // they went before it already
		}
	}
	return before
}

// needsAddress reports whether a method wants a pointer, and there is only a value.
func needsAddress(g *Global, ty Value) bool {
	_, ptr := g.Decl.Params[0].Type.(*Deref)
	return ptr && !isPointer(ty)
}

func (c Ctx) methodValue(e *Sel) (Stmt, Expr) {
	if !c.hasMethod(e.Name) || c.qualified(e) != nil {
		return nil, nil
	}
	c.promote(e)
	var ty Value
	quiet := c
	quiet.Uses, quiet.Need = nil, nil
	runs := c.effectful(e.X)
	if runs {
		ty = c.argType(e.X)
	} else if try(func() { _, ty = quiet.peek(e.X) }) != nil {
		return nil, nil
	}
	if ty == nil {
		return nil, nil
	}
	g := c.ownMethod(ty, e.Name)
	if g == nil || g.Decl == nil || g.Decl.Any {
		return nil, nil
	}
	if !isPlace(e.X) && !(runs && !needsAddress(g, ty)) {
		fail(e.At, "put this in a variable first, and then use its method %s", e.Name)
	}
	x := e.X
	if _, ptr := g.Decl.Params[0].Type.(*Deref); ptr && !isPointer(ty) {
		x = &AddressOf{e.At, x}
	} else if !ptr && isPointer(ty) {
		x = &Deref{e.At, x}
	}
	y := &Ident{At: e.At, Name: fmt.Sprintf("·method%d", e.At)}
	call := &Call{Fn: &Sel{X: y, At: e.At, Name: e.Name}, End: e.At, Spread: g.Decl.Rest}
	ft := &FuncType{At: e.At}
	for i, p := range g.Decl.Params[1:] {
		p.Name = fmt.Sprintf("·%d", i)
		ft.Params = append(ft.Params, p)
		call.Args = append(call.Args, &Ident{At: e.At, Name: p.Name})
	}
	body := []Stmt{&Return{At: e.At, X: call}}
	switch len(g.Decl.Results) {
	case 0:
		if g.Decl.Pure {
			ft.Result = g.Decl.Result
			break
		}
		body, ft.Result = []Stmt{&Do{Call: call}}, &Results{At: e.At}
	case 1:
		ft.Result = g.Decl.Results[0].Type
	default:
		ft.Result = &Results{List: g.Decl.Results}
	}
	return &Assign{At: e.At, Define: true, Names: []*Ident{y}, Values: []Expr{x}}, &FuncLit{ft, &Block{List: body, End: e.At}}
}
