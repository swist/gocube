package main

// errgroup.go: golang.org/x/sync/errgroup.
//
//	g, ctx := errgroup.WithContext(parent)
//	g.SetLimit(5)
//	g.Go(func() error { return step(ctx) })
//	if err := g.Wait(); err != nil { ... }
//
// A Group is a WaitGroup that also keeps the first error, and that ends ctx when there is one,
// or when Wait is done. So for the checker, this is
//
//	ctx, cancel := context.WithCancel(parent)
//	var g sync.WaitGroup
//	g.full()
//	g.Go(func() { if err := step(ctx); err != nil { cancel() } })
//	g.Wait()
//	cancel()
//	if err := (any error); err != nil { ... }
//
// With a limit, Go first waits until others are done. That is g.full(), which may wait for all
// of them. The error can be anything, because nothing is said about which one comes first.
//
// Only the checker sees this. The Go code that comes out has what you wrote.

import (
	"fmt"
	"go/token"
	"slices"
)

const errgroupPath = "golang.org/x/sync/errgroup"

// errGroup is a variable for a Group.
type errGroup struct {
	name, ctx, cancel string // the last two are empty for one without a context
	pkg               string // the name of errgroup here
	limited           bool
}

// errGroups rewrites the body of a func.
func (ck *Checker) errGroups(d *Decl) {
	pkg := ck.called(errgroupPath, "")
	if pkg == "" {
		return
	}
	lists := stmtLists(d.Body, false)
	var found []*errGroup
	for _, list := range lists {
		for i := 0; i < len(*list); i++ {
			if g, instead := ck.errGroupAt((*list)[i], pkg); g != nil {
				if declares(d, g.name) != 1 {
					fail(d.At, "give this errgroup.Group a name that nothing else in this func has")
				}
				if g.ctx != "" && g.ctx != "_" && declares(d, g.ctx) > 1 {
					// g, ctx := errgroup.WithContext(ctx) gives ctx a new value from here on. A
					// new name for the rest says the same.
					now := g.ctx + "'"
					instead[0].(*Assign).Names[0].Name = now
					for _, s := range (*list)[i+1:] {
						renames(s, g.ctx, now)
					}
				}
				*list = slices.Replace(*list, i, i+1, instead...)
				i += len(instead) - 1
				found = append(found, g)
			}
		}
	}
	if len(found) == 0 {
		return
	}
	visit(d.Body, func(n any) {
		for _, g := range found {
			if e, ok := n.(Expr); ok && g.call(e, "SetLimit") != nil {
				g.limited = true
			}
		}
	})
	for _, list := range stmtLists(d.Body, false) {
		for i := 0; i < len(*list); i++ {
			for _, g := range found {
				instead := g.rewrite((*list)[i])
				if instead == nil {
					continue
				}
				*list = slices.Replace(*list, i, i+1, instead...)
				i += len(instead) - 1
			}
		}
	}
}

func renames(s Stmt, from, to string) {
	params := func(ps []Param) {
		for i := range ps {
			if ps[i].Name == from {
				ps[i].Name = to
			}
		}
	}
	visit(s, func(n any) {
		switch n := n.(type) {
		case *Ident:
			if n.Name == from {
				n.Name = to
			}
		case *FuncLit:
			params(n.Type.Params)
			if r, ok := n.Type.Result.(*Results); ok {
				params(r.List)
			}
		}
	})
}

// stmtLists gives all lists of statements in b, with those of func literals or without.
func stmtLists(b *Block, own bool) (lists []*[]Stmt) {
	var walk func(n any)
	walk = func(n any) {
		switch n := n.(type) {
		case *FuncLit, *Routine:
			if own {
				return
			}
		case *Block:
			lists = append(lists, &n.List)
		case *If:
			lists = append(lists, &n.Else)
		}
		children(n, walk)
	}
	walk(b)
	return lists
}

// declares counts where a func declares a variable of that name.
func declares(d *Decl, name string) (n int) {
	params := func(ps []Param) {
		for _, p := range ps {
			if p.Name == name {
				n++
			}
		}
	}
	params(d.Params)
	params(d.Results)
	visit(d.Body, func(x any) {
		switch x := x.(type) {
		case *Assign:
			for _, id := range x.Names {
				if x.Define && id.Name == name {
					n++
				}
			}
		case *Var:
			if x.Name.Name == name {
				n++
			}
		case *Range:
			for _, id := range []*Ident{x.Key, x.Value} {
				if id != nil && id.Name == name {
					n++
				}
			}
		case *FuncLit:
			params(x.Type.Params)
		}
	})
	return n
}

// errGroupAt recognises a statement that makes a Group.
func (ck *Checker) errGroupAt(s Stmt, pkg string) (*errGroup, []Stmt) {
	is := func(e Expr, name string) bool {
		sel, ok := e.(*Sel)
		return ok && isIdent(sel.X, pkg) && sel.Name == name
	}
	group := func(id *Ident) Stmt {
		return &Var{At: id.At, Name: id, Type: &Sel{X: &Ident{At: id.At, Name: "sync"}, At: id.At, Name: "WaitGroup"}, ErrGroup: true}
	}
	switch s := s.(type) {
	case *Var:
		if is(s.Type, "Group") {
			return &errGroup{name: s.Name.Name, pkg: pkg}, []Stmt{group(s.Name)}
		}
	case *Assign:
		if !s.Define || len(s.Values) != 1 {
			return nil, nil
		}
		switch v := s.Values[0].(type) {
		case *AddressOf: // &errgroup.Group{}
			if lit, ok := v.X.(*StructLit); ok && is(lit.Type, "Group") && len(s.Names) == 1 {
				return &errGroup{name: s.Names[0].Name, pkg: pkg}, []Stmt{group(s.Names[0])}
			}
		case *Call:
			if isIdent(v.Fn, "new") && len(v.Args) == 1 && is(v.Args[0], "Group") && len(s.Names) == 1 {
				return &errGroup{name: s.Names[0].Name, pkg: pkg}, []Stmt{group(s.Names[0])}
			}
			if is(v.Fn, "WithContext") && len(s.Names) == 2 && s.Names[0].Name != "_" {
				g := &errGroup{name: s.Names[0].Name, pkg: pkg, ctx: s.Names[1].Name, cancel: fmt.Sprint("·cancel", s.At)}
				with := &Call{Fn: &Sel{X: &Ident{At: s.At, Name: ck.called("context", "context")}, At: s.At, Name: "WithCancel"}, Args: v.Args, End: v.End}
				return g, []Stmt{
					&Assign{At: s.At, Define: true, Names: []*Ident{s.Names[1], {At: s.At, Name: g.cancel}}, Values: []Expr{with}},
					group(s.Names[0]),
				}
			}
		}
	}
	return nil, nil
}

// call recognises g.name(...).
func (g *errGroup) call(e Expr, name string) *Call {
	c, ok := e.(*Call)
	if !ok || c.Bracket {
		return nil
	}
	if sel, ok := c.Fn.(*Sel); ok && isIdent(sel.X, g.name) && sel.Name == name {
		return c
	}
	return nil
}

func (g *errGroup) method(at token.Pos, name string) Stmt {
	return &Do{&Call{Fn: &Sel{X: &Ident{At: at, Name: g.name}, At: at, Name: name}, End: at}}
}

// ends is cancel(), if there is one.
func (g *errGroup) ends(at token.Pos) []Stmt {
	if g.cancel == "" {
		return nil
	}
	return []Stmt{&Do{&Call{Fn: &Ident{At: at, Name: g.cancel}, End: at}}}
}

// rewrite gives what stands for a statement that uses g, or nil if it stays as it is.
func (g *errGroup) rewrite(s Stmt) []Stmt {
	if do, ok := s.(*Do); ok {
		if call := g.call(do.Call, "Go"); call != nil && len(call.Args) == 1 {
			at := call.Fn.Pos()
			body := &Block{List: []Stmt{&Return{At: call.Args[0].Pos(), X: &Call{Fn: call.Args[0], End: call.End}}}, End: call.End}
			if lit, ok := call.Args[0].(*FuncLit); ok {
				body = lit.Body
			}
			if _, done := call.Args[0].(*Routine); done {
				return nil
			}
			g.returns(body)
			now := &Do{&Call{Fn: call.Fn, Args: []Expr{&Routine{At: call.Args[0].Pos(), Body: body}}, End: call.End}}
			if g.limited {
				return []Stmt{g.method(at, "·full"), now}
			}
			return []Stmt{now}
		}
	}
	var at token.Pos
	place := g.waits(s, &at)
	if place == nil {
		return nil
	}
	*place = &Call{Fn: &Ident{At: at, Name: g.pkg + ".Group.Wait"}, End: at,
		Args: []Expr{&Known{at, VPrim{Op: opaque + "the group"}, prim("*", VPrim{Op: opaque + g.pkg + ".Group"})}}}
	return append(append([]Stmt{g.method(at, "Wait")}, g.ends(at)...), s)
}

// returns rewrites each return of an error.
func (g *errGroup) returns(body *Block) {
	for _, list := range stmtLists(body, true) {
		for i := 0; i < len(*list); i++ {
			r, ok := (*list)[i].(*Return)
			if !ok || r.X == nil {
				continue
			}
			instead := []Stmt{&Return{At: r.At}}
			if isNil(r.X) {
				// nothing to do
			} else if g.cancel == "" {
				instead = slices.Insert(instead, 0, Stmt(&Assign{At: r.At, Names: []*Ident{{At: r.At, Name: "_"}}, Values: []Expr{r.X}}))
			} else {
				err := func() *Ident { return &Ident{At: r.At, Name: fmt.Sprint("·err", r.At)} }
				instead = slices.Insert(instead, 0,
					Stmt(&Assign{At: r.At, Define: true, Names: []*Ident{err()}, Values: []Expr{r.X}}),
					Stmt(&If{At: r.At, Cond: &Binary{r.At, token.NEQ, err(), &Ident{At: r.At, Name: "nil"}}, Then: &Block{List: g.ends(r.At), End: r.At}}))
			}
			*list = slices.Replace(*list, i, i+1, instead...)
			i += len(instead) - 1
		}
	}
}

// waits finds g.Wait() in a statement, if it's the first thing there that does anything.
func (g *errGroup) waits(s Stmt, at *token.Pos) *Expr {
	var in func(e *Expr) *Expr
	first := func(list []Expr) *Expr {
		for i := range list {
			if p := in(&list[i]); p != nil {
				for j, e := range list {
					if j != i && !plain(e) {
						fail(*at, "give %s.Wait() a line of its own, because other parts of this may run before it", g.name)
					}
				}
				return p
			}
		}
		return nil
	}
	in = func(e *Expr) *Expr {
		if c := g.call(*e, "Wait"); c != nil {
			*at = c.Fn.Pos()
			return e
		}
		switch x := (*e).(type) {
		case *Tuple:
			return first(x.List)
		case *Call:
			return first(x.Args)
		case *Binary:
			if x.Op != token.LAND && x.Op != token.LOR {
				if p := in(&x.L); p != nil && plain(x.R) {
					return p
				}
			}
		}
		return nil
	}
	switch s := s.(type) {
	case *Do:
		return in(&s.Call)
	case *Return:
		if s.X != nil {
			return in(&s.X)
		}
	case *Assign:
		return first(s.Values)
	case *Store:
		if _, ok := s.Place.(*Ident); ok {
			return in(&s.Value)
		}
	case *If:
		if s.Init != nil {
			return g.waits(s.Init, at)
		}
		return in(&s.Cond)
	}
	return nil
}

// plain reports whether e is the same before and after anything else runs.
func plain(e Expr) bool {
	switch e := e.(type) {
	case nil, *Num, *Str:
		return true
	case *Ident:
		return e.Name == "nil" || e.Name == "true" || e.Name == "false"
	case *StructLit:
		return !slices.ContainsFunc(e.Values, func(x Expr) bool { return !plain(x) })
	}
	return false
}
