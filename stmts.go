package main

// stmts.go: checking statements. The theory has no assignment, so a body is
// read as one expression. `x = x + 1` makes a new x that hides the old one, and
// a loop becomes a function of the variables it changes.
//
// Each method takes `then`, which checks whatever runs next. An if hands it to
// both of its branches, so what follows is checked once per way of getting
// there, each time knowing what that way implies.

import "go/token"

// body checks the body of a function. ret checks what is returned.
func (c Ctx) body(b *Block, want Value, ret func(Ctx, Expr) Term) Term {
	c.Return, c.Want, c.Break, c.Continue, c.Body = ret, want, nil, nil, b
	return c.stmts(b.List, func(c Ctx) Term {
		if c.Owner {
			return ret(c, nil)
		}
		fail(b.End, "the end can be reached without a return")
		return nil
	})
}

func (c Ctx) stmts(list []Stmt, then func(Ctx) Term) Term {
	if len(list) == 0 {
		return then(c)
	}
	if c.Owner {
		return c.orSplit(func(c Ctx) Term { return c.stmt(list, then) })
	}
	return c.stmt(list, then)
}

func (c Ctx) stmt(list []Stmt, then func(Ctx) Term) Term {
	next := func(c Ctx) Term { return c.stmts(list[1:], then) }
	made := c.Made
	c.Made = nil

	switch s := list[0].(type) {
	case *Assert:
		in := c
		in.Spec = true
		v := eval(c.Env, in.check(s.X, vBool))
		c.mustProve(s.X.Pos(), "this", v)
		return next(c.assume(v, true))

	case *Promise:
		return next(c.promises(s, made))

	case *Return:
		if s.X == nil && !c.Owner {
			fail(s.At, "this return needs a value")
		}
		if s.X == nil {
			return c.Return(c, nil)
		}
		return c.hoist(s.X, true, c.Return)

	case *Assign:
		return c.assign(s, next)

	case *Store:
		return c.store(s, next)

	case *Do:
		return c.do(s, next)

	case *Go:
		return c.goStmt(s, next)

	case *Send:
		return c.send(s, next)

	case *Select:
		return c.selects(s, next)

	case *Defer:
		return c.deferred(s, next)

	case *Var:
		return c.group(s, next)

	case *Jump:
		jump := c.Break
		if s.Go == token.CONTINUE {
			jump = c.Continue
		}
		if jump == nil {
			fail(s.At, "%s outside a loop", s.Go)
		}
		return jump(c)

	case *If:
		return c.block(prefix(s.Init), func(in Ctx) Term {
			out := func(c2 Ctx) Term { return next(c2.leave(c)) }
			return in.hoist(s.Cond, false, func(in Ctx, x Expr) Term {
				cond := in.check(x, vBool)
				cv := eval(in.Env, cond)
				if b, ok := cv.(VVar); ok && !c.Pure {
					// A proof about b: in each branch, it's about true or false.
					return TIf{cond,
						in.replace(b.Level, VLit{true}).assume(cv, true).inner().stmts(s.Then.List, out),
						in.replace(b.Level, VLit{false}).assume(cv, false).inner().stmts(s.Else, out)}
				}
				if is, ok := cv.(VLit); ok && in.Twice { // the other branch never runs
					return in.assume(cv, is.V == true).sharpen().inner().stmts(map[bool][]Stmt{true: s.Then.List, false: s.Else}[is.V == true], out)
				}
				return TIf{cond,
					in.assume(cv, true).sharpen().inner().stmts(s.Then.List, out),
					in.assume(cv, false).sharpen().inner().stmts(s.Else, out)}
			})
		})

	case *Block:
		return c.block(s.List, func(c2 Ctx) Term { return next(c2.leave(c)) })

	case *Switch:
		return c.dataSwitch(s, next)

	case *Visit:
		return c.visitKey(s, next)

	case *Range:
		return c.hoist(s.Over, false, func(c Ctx, x Expr) Term {
			r := *s
			r.Over = c.named(x)
			return c.rangeLoop(&r, next)
		})

	case *For:
		return c.block(prefix(s.Init), func(in Ctx) Term {
			return in.loop(s, func(c2 Ctx) Term { return next(c2.leave(c)) })
		})
	}
	panic("stmts")
}

func prefix(s Stmt) []Stmt {
	if s == nil {
		return nil
	}
	return []Stmt{s}
}

// ---- Variables

// inner opens a block. leave closes it: what the block declared goes out of
// sight, and what it assigned to outer variables stays.
func (c Ctx) inner() Ctx {
	c.Scope = c.level()
	return c
}

func (c Ctx) leave(outer Ctx) Ctx {
	c.Locals = append([]Local(nil), c.Locals...)
	for i := outer.level(); i < len(c.Locals); i++ {
		if c.Locals[i].ID >= outer.level() {
			c.Locals[i].Hidden = true
		}
	}
	c.Scope, c.Break, c.Continue = outer.Scope, outer.Break, outer.Continue
	return c
}

// block runs list in a new block, which `then` is still part of.
func (c Ctx) block(list []Stmt, then func(Ctx) Term) Term {
	return c.inner().stmts(list, then)
}

func (c Ctx) assign(s *Assign, next func(Ctx) Term) Term {
	if c.Owner && c.hoists(&Tuple{s.Values}) {
		if len(s.Values) == 1 {
			return c.hoist(s.Values[0], true, func(c Ctx, x Expr) Term {
				if _, known := x.(*Known); !known && c.effectful(x) {
					return c.assignEffect(&Assign{s.At, s.Define, s.Names, []Expr{x}}, next)
				}
				return c.assignPlain(&Assign{s.At, s.Define, s.Names, []Expr{x}}, next)
			})
		}
		return c.hoistAll(s.Values, func(c Ctx, es []Expr) Term {
			return c.assignPlain(&Assign{s.At, s.Define, s.Names, es}, next)
		})
	}
	if c.Owner && len(s.Values) == 1 && c.effectful(s.Values[0]) {
		return c.assignEffect(s, next)
	}
	return c.assignPlain(s, next)
}

func (c Ctx) assignPlain(s *Assign, next func(Ctx) Term) Term {
	if len(s.Values) == 1 && len(s.Names) == 2 {
		if call, ty := c.mapIndex(s.Values[0]); isMap(ty) {
			return c.commaOk(s, call, next)
		}
	}
	if len(s.Values) != len(s.Names) {
		fail(s.At, "%s, but one value", plural(len(s.Names), "variable"))
	}
	out := c
	var vals []Term
	for i, id := range s.Names {
		if id.Name == "_" {
			c.infer(s.Values[i])
			fail(id.At, "_ isn't supported here")
		}
		v := c.target(id, s.Define)
		value := c.named(s.Values[i])
		if appended(value) != nil && !s.Define {
			var known Ctx
			known, value = c.appendTo(id, value)
			out.Facts = append(out.Facts[:len(out.Facts):len(out.Facts)], known.Facts[len(c.Facts):]...)
		}
		v.New = isNew(s.Values[i]) || appended(s.Values[i]) != nil
		var t Term
		if s.Define {
			v.ID = out.level()
			t, v.Type = c.infer(value)
		} else {
			t = c.check(value, v.Type)
		}
		vals = append(vals, t)
		out = out.add(v, eval(c.Env, t))
	}
	return TLet{vals, next(out)}
}

// target finds the variable that is assigned to. If it's new, the caller has to
// fill in its type and ID.
func (c Ctx) target(id *Ident, define bool) Local {
	old := c.lookup(id.Name)
	if define {
		c.noShadow(id.Name, id.At)
		if old >= 0 && c.Locals[old].ID >= c.Scope {
			fail(id.At, "%s is already declared in this block, so use = instead", id.Name)
		}
		return Local{Name: id.Name, At: id.At}
	}
	if old < 0 {
		fail(id.At, "undefined variable: %s", id.Name)
	}
	if old < c.Literal {
		fail(id.At, "a func literal can't change %s, which belongs to the function around it", id.Name)
	}
	if l := c.Locals[old]; l.Borrow != "" {
		fail(id.At, "%s is borrowed from the caller, so it has to stay the same slice", id.Name)
	}
	return Local{Name: id.Name, Type: c.Locals[old].Type, ID: c.Locals[old].ID, At: c.Locals[old].At}
}

// add puts one more variable in scope, with a known value.
func (c Ctx) add(l Local, v Value) Ctx {
	n := len(c.Env)
	c.Locals = append(c.Locals[:n:n], l)
	c.Env = append(c.Env[:n:n], v)
	return c
}

// current finds the latest Local for a variable.
func (c Ctx) current(id int) int {
	for i := len(c.Locals) - 1; ; i-- {
		if c.Locals[i].ID == id {
			return i
		}
	}
}

// unknown gives a variable a value that nothing is known about.
func (c Ctx) unknown(l Local) Ctx {
	x := c.fresh(l.Name)
	c = c.add(l, x)
	if r := inRange(l.Type, x); r != nil {
		c = c.assume(r, true)
	}
	return c
}

// kept says what stays the same about the variable l, which a loop changes and which was
// before at first: if only its elements change, a slice keeps its length, and a map stays
// a map.
func (c Ctx) kept(s *For, l Local, before Value) Ctx {
	now := c.Env[c.level()-1]
	switch {
	case !lends(l.Type) || !keepsLength(s, l.Name):
	case isSlice(l.Type):
		c = c.assume(prim("==", prim("len", now), prim("len", before)), true)
	default:
		c = c.assume(sameKey(vBool, prim("made", now), prim("made", before)), true)
	}
	return c
}

// assigned lists the variables that change, anywhere inside: by =, or because a call
// may write to their elements. Those in params are declared around the list.
func (c Ctx) assigned(list []Stmt, params ...string) []*Ident {
	ids := assigned(list, params...)
	visit(&Block{List: list}, func(n any) {
		call, ok := n.(*Call)
		if !ok || call.Bracket {
			return
		}
		for k, a := range call.Args {
			if x, ok := a.(*Ident); ok && c.borrows(call.Fn, k) == "owns" {
				ids = append(ids, x)
			}
		}
	})
	return ids
}

func assigned(list []Stmt, params ...string) (ids []*Ident) {
	declared := map[string]bool{}
	for _, n := range params {
		declared[n] = true
	}
	for _, s := range list {
		switch s := s.(type) {
		case *Assign:
			for _, id := range s.Names {
				if !s.Define || declared[id.Name] { // x, err := also changes an err that is there
					ids = append(ids, id)
				}
				declared[id.Name] = true
			}
		case *Var:
			declared[s.Name.Name] = true
		case *Store: // p.X = 1 changes p, unless p is a pointer
			for x := s.Place; x != nil; {
				switch v := x.(type) {
				case *Sel:
					x = v.X
					continue
				case *Call: // xs[i] = 1
					x = v.Fn
					continue
				case *Ident:
					if e, ok := s.Place.(*Call); ok && e.Fn == x {
						ids = append(ids, &Ident{At: v.At, Name: v.Name})
						break
					}
					ids = append(ids, &Ident{At: v.At, Name: v.Name, Inside: x != s.Place})
				}
				break
			}
		case *Visit:
			for _, id := range []*Ident{s.Key, s.Value} {
				if id != nil {
					declared[id.Name] = true
				}
			}
		case *Do: // copy(xs, ys) and delete(m, k)
			if call, ok := s.Call.(*Call); ok && !call.Bracket {
				if f, ok := call.Fn.(*Ident); ok && (f.Name == "copy" || f.Name == "delete") && len(call.Args) > 0 {
					x, inside := call.Args[0], false
					for {
						f, ok := x.(*Sel)
						if !ok {
							break
						}
						x, inside = f.X, true
					}
					if x, ok := x.(*Ident); ok {
						ids = append(ids, &Ident{At: x.At, Name: x.Name, Inside: inside})
					}
				}
			}
		case *Block:
			ids = append(ids, assigned(s.List)...)
		case *Select:
			for _, k := range s.Cases {
				ids = append(ids, assigned(append(prefix(k.Do), k.Body.List...))...)
			}
		case *If:
			ids = append(ids, assigned(prefix(s.Init))...)
			ids = append(ids, assigned(s.Then.List)...)
			ids = append(ids, assigned(s.Else)...)
		case *For:
			ids = append(ids, assigned(prefix(s.Init))...)
			ids = append(ids, assigned(prefix(s.Post))...)
			ids = append(ids, assigned(s.Body.List)...)
		case *Switch:
			for _, k := range s.Cases {
				ids = append(ids, assigned(k.Body.List)...)
			}
		case *Range:
			ids = append(ids, assigned(s.Loop.Body.List)...)
		}
	}
	return ids
}

// ---- Loops

// changes gives the IDs of the variables that a loop changes.
func (c Ctx) changes(s *For) (vars []int) {
	for _, id := range c.assigned([]Stmt{s}) {
		i := c.lookup(id.Name)
		if i >= 0 && id.Inside && isPointer(c.Locals[i].Type) {
			continue // the memory changes, and the pointer to it doesn't
		}
		if i >= 0 && !contains(vars, c.Locals[i].ID) {
			vars = append(vars, c.Locals[i].ID)
		}
	}
	return vars
}

// loop checks a for loop. The idea: forget everything about the variables the
// loop changes, except the invariants. Then one round stands for all of them.
func (c Ctx) loop(s *For, after func(Ctx) Term) Term {
	if c.Owner {
		return c.ownerLoop(s, after)
	}
	vars := c.changes(s)
	if !c.Pure {
		fail(s.At, "a proof can't contain a loop: use a switch and recursion")
	}
	if len(vars) == 0 {
		fail(s.At, "this loop changes no variable, so it would never end")
	}

	// top is the start of any round: each variable is an unknown.
	top := c.bind("self", nil)
	top.Locals[c.level()].Hidden = true
	for _, id := range vars {
		l := c.Locals[c.current(id)]
		top = top.unknown(l)
		top = top.kept(s, l, c.Env[c.current(id)])
	}
	// with gives the variables other values: those they have in some Ctx.
	with := func(c2 Ctx) Env {
		env := append(Env(nil), top.Env[:c.level()+1]...)
		for _, id := range vars {
			env = append(env, c2.Env[c2.current(id)])
		}
		return env
	}

	// The invariants: true at the start, so assume them at the top.
	var invs []Term
	for _, e := range s.Invariants {
		spec := top
		spec.Spec = true
		t := spec.check(e, vBool)
		invs = append(invs, t)
		c.mustProve(e.Pos(), "that this invariant is true when the loop starts", eval(with(c), t))
		top = top.assume(eval(top.Env, t), true)
	}

	cond := top.check(s.Cond, vBool)
	cv := eval(top.Env, cond)
	round := top.assume(cv, true)
	smaller := round.measure(s)

	// again is the end of a round. The invariants must be true once more, and
	// something must have moved towards the end.
	again := func(c2 Ctx) Term {
		for i, t := range invs {
			c2.mustProve(s.Invariants[i].Pos(), "that a round of the loop keeps this invariant", eval(with(c2), t))
		}
		done := false
		for _, m := range smaller {
			done = done || c2.proves(m(with(c2)))
		}
		if !done {
			at := s.At
			if s.Decreases != nil {
				at = s.Decreases.Pos()
			}
			why := "nothing in its condition gets closer to stopping it"
			if s.Decreases != nil {
				why = "this doesn't always decrease"
			}
			fail(at, "can't prove that this loop ends: %s", why)
		}
		// Go round again, by calling the loop with the new values.
		var t Term = TVar{len(c2.Locals) - 1 - c.level()}
		for _, id := range vars {
			t = TApp{t, TVar{len(c2.Locals) - 1 - c2.current(id)}}
		}
		return t
	}
	round = round.inner()
	round.Continue = func(c2 Ctx) Term {
		return c2.leave(top).stmts(prefix(s.Post), again)
	}
	round.Break = func(c2 Ctx) Term { return after(c2.leave(top)) }

	step := TIf{cond, round.stmts(s.Body.List, round.Continue), after(top.assume(cv, false))}

	lambda := func(body Term) Term {
		for i := len(vars) - 1; i >= 0; i-- {
			body = TLam{c.Locals[c.current(vars[i])].Name, body}
		}
		return TLam{"self", body}
	}
	var t Term = TLoop{len(vars), lambda(cond), lambda(step)}
	for _, id := range vars {
		t = TApp{t, TVar{len(c.Locals) - 1 - c.current(id)}}
	}
	return t
}

func contains(ids []int, id int) bool {
	for _, x := range ids {
		if x == id {
			return true
		}
	}
	return false
}

// measure lists reasons why the loop could end. Each says, given the values
// after a round, that some int moved strictly one way. There are finitely many
// ints, and comparing them means a wrap-around doesn't count as moving, so that
// can't go on forever.
func (c Ctx) measure(s *For) (out []func(Env) Value) {
	if s.Decreases != nil {
		t := c.check(s.Decreases, vInt)
		old := eval(c.Env, t)
		return append(out, func(env Env) Value { return prim("<", eval(env, t), old) })
	}
	// For a condition l < r: l goes up while r doesn't, or r goes down while l
	// doesn't.
	var visit func(e Expr)
	visit = func(e Expr) {
		b, ok := e.(*Binary)
		if !ok {
			return
		}
		l, r := b.L, b.R
		switch b.Op {
		case token.LAND:
			visit(l)
			visit(r)
			return
		case token.GTR, token.GEQ:
			l, r = r, l
		case token.LSS, token.LEQ:
		default:
			return
		}
		lt, rt, ty := c.numbers(l, r)
		less := func(op string, a, b Value) Value {
			if isUnsigned(ty) {
				op = "u" + op
			}
			return prim(op, a, b)
		}
		lo, ro := eval(c.Env, lt), eval(c.Env, rt)
		out = append(out, func(env Env) Value {
			return both(less("<", lo, eval(env, lt)), less("<=", eval(env, rt), ro))
		}, func(env Env) Value {
			return both(less("<=", lo, eval(env, lt)), less("<", eval(env, rt), ro))
		})
	}
	visit(s.Cond)
	return out
}

// rangeLoop rewrites a range as a counting loop, and adds the invariant that
// the count is in range. The names with a dot can't clash with yours.
func (c Ctx) rangeLoop(s *Range, next func(Ctx) Term) Term {
	at := s.Loop.At
	id := func(name string) *Ident { return &Ident{At: at, Name: name} }
	bin := func(l Expr, op token.Token, r Expr) Expr { return &Binary{at, op, l, r} }
	zero := &Num{at, 0}

	if t, ty := c.peek(s.Over); isChan(ty) {
		return c.rangeChan(s, eval(c.Env, t), ty, next)
	}
	key := id("·i")
	if s.Key != nil && s.Key.Name != "_" {
		key = s.Key
	}
	for _, a := range c.assigned(s.Loop.Body.List) {
		if a.Name == key.Name {
			fail(a.At, "%s counts the rounds of a range loop, so it can't be changed here", a.Name)
		}
	}
	over := id("·over")
	var end Expr = over
	loop := *s.Loop
	t, ty := c.peek(s.Over)
	if isMap(ty) {
		return c.rangeMap(s, next)
	}
	if !equal(c.level(), ty, vInt) {
		if p, ok := ty.(VPrim); !ok || p.Op != "[]" {
			fail(s.Over.Pos(), "range needs a slice, a map, a channel or an int, but this has type %s", c.show(ty))
		}
		end = &Call{Fn: id("len"), Args: []Expr{over}}
		if c.lookup("len") >= 0 {
			fail(at, "len is shadowed, so range can't be checked here")
		}
		if s.Value != nil && s.Value.Name != "_" {
			first := &Assign{At: at, Define: true, Names: []*Ident{s.Value},
				Values: []Expr{&Call{Fn: over, Args: []Expr{key}, Bracket: true}}}
			body := *loop.Body
			body.List = []Stmt{first, loop.Body}
			loop.Body = &body
		}
	} else if s.Value != nil {
		fail(s.Value.At, "ranging over an int gives only one value")
	}
	loop.Init = &Assign{At: at, Define: true, Names: []*Ident{over, key}, Values: []Expr{&Known{s.Over.Pos(), eval(c.Env, t), ty}, zero}}
	loop.Cond = bin(key, token.LSS, end)
	loop.Post = &Assign{At: at, Names: []*Ident{key}, Values: []Expr{bin(key, token.ADD, &Num{at, 1})}}
	loop.Invariants = append([]Expr{bin(bin(zero, token.LEQ, key), token.LAND,
		bin(bin(key, token.LEQ, end), token.LOR, bin(key, token.EQL, zero)))}, s.Loop.Invariants...)
	return c.stmts([]Stmt{&loop}, next)
}
