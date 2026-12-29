package main

// vars.go: the variables of a package.
//
//	pure var Primes = []int{2, 3, 5}
//	pure var ErrEmpty = errors.New("empty")
//
// The word pure says that nobody ever changes it, so that everybody may look at it. The
// checker knows its value, or what the call that made it ensures. If it's a pointer, then
// what it points to stays the same as well.
//
// Whatever gocube can see is checked for that: all of the package's files. It can't see
// other packages. They could assign to an exported variable, or write through a pointer.

import (
	"fmt"
	"go/ast"
	goparser "go/parser"
	"go/token"
)

// packageVars parses what comes after pure var, if that's ordinary Go.
func (p *parser) packageVars(d Decl) (out []*Decl) {
	spec := func() {
		first := p.i
		ids, op := p.names()
		var typ Expr
		if op.kind != token.ASSIGN {
			typ = p.typ()
		}
		var values []Expr
		if p.got(token.ASSIGN) {
			for {
				values = append(values, p.expr())
				if !p.got(token.COMMA) {
					break
				}
			}
			if len(values) != len(ids) {
				fail(ids[0].At, "%s but %s", plural(len(ids), "variable"), plural(len(values), "value"))
			}
		}
		for i, id := range ids {
			v := d
			v.Kind, v.Name, v.Result, v.At = "var", id.Name, typ, id.At
			v.First, v.NameTok, v.Open, v.Close, v.Last = first, first, first+1, first+1, p.i
			if values != nil {
				v.X = values[i]
			}
			out = append(out, &v)
		}
	}
	if !p.got(token.LPAREN) {
		spec()
		p.endDecl()
		return out
	}
	for p.peek().kind != token.RPAREN {
		if spec(); !p.got(token.SEMICOLON) {
			break
		}
	}
	p.want(token.RPAREN)
	p.endDecl()
	return out
}

// isValue tells a value of a bundle from ordinary Go: pure var X = Functor[Slice]{Map: ...}.
// For a struct, it can't tell yet.
func (p *parser) isValue() bool {
	i := p.i
	if p.toks[i].kind != token.IDENT {
		return false
	}
	if i++; p.toks[i].kind == token.LBRACK {
		return p.toks[i+1].kind == token.IDENT && p.toks[i+2].kind != token.RBRACK // pure var X[A any], and not X [N]int
	}
	if p.toks[i].kind != token.ASSIGN || p.toks[i+1].kind != token.IDENT {
		return false
	}
	depth := 0
	for i += 2; ; i++ {
		switch p.toks[i].kind {
		case token.LBRACK:
			depth++
			continue
		case token.RBRACK:
			depth--
			continue
		case token.PERIOD, token.IDENT:
			continue
		case token.COMMA:
			if depth > 0 {
				continue
			}
		case token.LBRACE:
			if depth > 0 {
				continue
			}
			next := p.toks[i+1:]
			for next[0].kind == token.SEMICOLON {
				next = next[1:]
			}
			return next[0].kind == token.IDENT && next[1].kind == token.COLON
		}
		if depth == 0 {
			return false
		}
	}
}

// variable declares a variable that never changes.
func (ck *Checker) variable(d *Decl) {
	if d.Name == "_" {
		return
	}
	if builtin[d.Name] {
		fail(d.At, "%s can't be used as a declaration's name", d.Name)
	}
	c := ck.newCtx(d)
	c.Pure, c.Owner = true, true
	log := ck.newLog(d)
	log.main = c.begins(d.Name, "", log)
	c.Thread = log.main
	g := &Global{Decl: d}
	var want Value
	if d.Result != nil {
		var t Term
		if d.Changes { // it may have a mutex
			t, _ = c.infer(d.Result)
		} else {
			t, _ = c.typ(d.Result)
		}
		want = eval(nil, t)
	}
	set := func(v, ty Value) {
		if d.Changes {
			if lends(ty) && d.X != nil && !isNew(d.X) {
				fail(d.X.Pos(), "funcs may write to %s, so it needs a value of its own: make(...), or a literal", d.Name)
			}
			ck.changing(d, v, ty)
			return
		}
		if hasMutex(ty) || isGroup(ty) {
			fail(d.At, "something with a mutex changes, so it can't be a pure var")
		}
		g.Type, g.Val = ty, v
		ck.Globals[d.Name] = g
		ck.Vars[d.Name] = true
	}
	if d.Proof {
		ck.Ghosts = append(ck.Ghosts, d.Name)
		set(VPrim{Op: opaque + "(" + d.Name + " at the start)"}, want)
		return
	}
	if d.X == nil {
		z := c.zero(want)
		if z == nil {
			fail(d.At, "this starts as zero, and that isn't allowed or not known here")
		}
		set(z, want)
		return
	}
	if lit, ok := d.X.(*StructLit); ok && d.Changes && want == nil {
		if lit, ok := c.fill(lit).(*StructLit); ok {
			if t, ty := c.structLit(lit); hasMutex(ty) {
				set(eval(nil, t), ty)
				return
			}
		}
	}
	c.hoist(d.X, true, func(c Ctx, x Expr) Term {
		return c.effect(x, want, func(c2 Ctx, t Term, ty Value) Term {
			v := eval(c2.Env, t)
			if len(c2.Env) == 0 {
				set(v, ty)
				return done
			}
			// What the call gave gets the name of the variable. All that was said about
			// it goes for that.
			name := Value(VPrim{Op: opaque + d.Name})
			swap := func(w Value) (Value, bool) {
				if _, unknown := v.(VVar); unknown {
					w = exchange(c2.level(), w, v, name)
				}
				return w, inScopeOf(0, w)
			}
			if closed, ok := swap(v); ok {
				set(closed, ty)
			} else {
				set(name, ty)
			}
			for _, f := range c2.Facts {
				if w, ok := swap(f.V); ok && mentionsName(w, opaque+d.Name) {
					ck.Axioms = append(ck.Axioms, Fact{w, f.Is, 0})
				}
			}
			for _, m := range c2.Held {
				ptr, ok1 := swap(m.Ptr)
				val, ok2 := swap(m.Val)
				if ok1 && ok2 && m.Unless == nil {
					ck.Cells++
					ck.Frozen = append(ck.Frozen, cell{Ptr: ptr, Val: val, Type: m.Type, Read: true, ID: ck.Cells})
				}
			}
			return done
		})
	})
}

// inScopeOf reports whether v only uses the first n variables.
func inScopeOf(n int, v Value) bool {
	free := map[string]bool{}
	unknownsIn(v, free)
	for k := range free {
		if k[0] >= '0' && k[0] <= '9' {
			i := 0
			fmt.Sscan(k, &i)
			if i >= n && i < 1<<30 {
				return false
			}
		}
	}
	return true
}

func mentionsName(v Value, op string) bool {
	free := map[string]bool{}
	unknownsIn(v, free)
	return free[op]
}

// unchanged reports a file that assigns to a pure var.
func unchanged(name string, src []byte, vars map[string]bool) (err error) {
	any := false
	for _, is := range vars {
		any = any || is
	}
	if !any {
		return nil
	}
	files := token.NewFileSet()
	f, err := goparser.ParseFile(files, name, src, 0)
	if err != nil {
		return err
	}
	ours := map[*ast.Ident]bool{} // uses of a variable of the package
	for _, id := range f.Unresolved {
		ours[id] = vars[id.Name]
	}
	is := func(e ast.Expr) *ast.Ident {
		for {
			switch x := e.(type) {
			case *ast.ParenExpr:
				e = x.X
			case *ast.SelectorExpr:
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			case *ast.Ident:
				if vars[x.Name] && (ours[x] || x.Obj != nil && f.Scope.Objects[x.Name] == x.Obj) {
					return x
				}
				return nil
			default:
				return nil
			}
		}
	}
	bad := func(e ast.Expr) {
		if id := is(e); id != nil && err == nil {
			err = &posError{files.Position(id.Pos()), id.Name + " is declared with pure var, so nothing may change it"}
		}
	}
	ast.Inspect(f, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			if n.Tok != token.DEFINE {
				for _, x := range n.Lhs {
					bad(x)
				}
			}
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				bad(n.Key)
				if n.Value != nil {
					bad(n.Value)
				}
			}
		case *ast.IncDecStmt:
			bad(n.X)
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				bad(n.X)
			}
		case *ast.CallExpr:
			if id, ok := n.Fun.(*ast.Ident); ok && (id.Name == "delete" || id.Name == "copy" || id.Name == "clear") && len(n.Args) > 0 {
				bad(n.Args[0])
			}
		}
		return err == nil
	})
	return err
}
