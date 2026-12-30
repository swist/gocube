package main

// stmts.go: checking statements. The theory has no assignment, so a body is
// read as one expression. `x = x + 1` makes a new x that hides the old one, and
// a loop becomes a function of the variables it changes.
//
// Each method takes `then`, which checks whatever runs next. An if hands it to
// both of its branches, so what follows is checked once per way of getting
// there, each time knowing what that way implies.

import (
	"fmt"
	"go/token"
)

// body checks the body of a function. ret checks what is returned.
func (c Ctx) body(b *Block, want Value, ret func(Ctx, Expr) Term) Term {
	c.Return, c.Want, c.Break, c.Continue, c.Labels, c.Body = ret, want, nil, nil, nil, b
	return c.stmts(b.List, func(c Ctx) Term {
		if c.Owner {
			return ret(c, nil)
		}
		fail(b.End, "the end can be reached without a return")
		return nil
	})
}

func (c Ctx) stmts(list []Stmt, then func(Ctx) Term) Term {
	c = c.settleGiven()
	if len(list) == 0 {
		return then(c)
	}
	if c.Owner {
		if before := c.methodValues(list[0]); before != nil {
			list = append(before, list...)
		}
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
		c.First = true
		return c.hoist(s.X, true, func(c Ctx, x Expr) Term {
			c.First = false
			return c.Return(c, x)
		})

	case *Assign:
		if s.Box {
			return c.store(&Store{s.At, &Deref{s.Names[0].At, s.Names[0]}, s.Values[0]}, next)
		}
		if t := c.localFunc(s, next); t != nil {
			return t
		}
		if t := c.viewDecl(s, next); t != nil {
			return t
		}
		if t := c.resliced(s, next); t != nil {
			return t
		}
		if c.Owner && !c.Spec {
			for i, id := range s.Names {
				if i < len(s.Values) && len(s.Names) == len(s.Values) && c.deep(id) {
					var ty Value
					if k := c.lookup(id.Name); !s.Define && k >= 0 {
						ty = c.Locals[k].Type
					} else if try(func() { _, ty = c.peek(s.Values[i]) }) != nil {
						continue // reported below
					}
					c.allNew(s.Values[i], levels(ty))
				}
			}
		}
		if !s.Define && c.Owner {
			for i, id := range s.Names {
				if k := c.lookup(id.Name); k >= 0 && lends(c.Locals[k].Type) {
					var grow *Call
					if i < len(s.Values) {
						grow = c.builtinCall(s.Values[i], "append")
					}
					c = c.replaces(id, grow)
				}
			}
		}
		if s.Define && len(s.Names) == 1 && len(s.Values) == 1 {
			if a := c.mutexVar(s.Names[0], s.Type, s.Values[0]); a != nil {
				s.Values = a.Values
			}
			return c.assign(s, func(c Ctx) Term { return c.boxed(s.Names[0], next) })
		}
		return c.assign(s, next)

	case *runLit:
		return c.runLit(s, next)

	case *Const:
		return next(c.constStmt(s))

	case *assume:
		return next(c.assume(s.V(c), true))

	case *Breakable:
		in := c.inner()
		out := func(c2 Ctx) Term { return next(c2.leave(c)) }
		if s.Label != "" {
			in.Labels = append(c.Labels[:len(c.Labels):len(c.Labels)], label{s.Label, out, nil})
		} else {
			in.Break = out
		}
		return in.stmts(s.Body.List, out)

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
		if a := c.mutexVar(s.Name, s.Type, nil); a != nil {
			s.As = a
		}
		if s.As != nil {
			return c.assign(s.As, next)
		}
		return c.group(s, func(c Ctx) Term { return c.boxed(s.Name, next) })

	case *Jump:
		jump := c.Break
		if s.Go == token.CONTINUE {
			jump = c.Continue
		}
		if s.Label != "" {
			jump = nil
			for _, l := range c.Labels {
				if l.name == s.Label && s.Go == token.CONTINUE {
					jump = l.next
				} else if l.name == s.Label {
					jump = l.end
				}
			}
			if jump == nil {
				fail(s.At, "there is no loop around this that is called %s", s.Label)
			}
		}
		if jump == nil {
			fail(s.At, "%s outside a loop", s.Go)
		}
		return jump(c)

	case *If:
		return c.block(prefix(s.Init), func(in Ctx) Term {
			out := func(c2 Ctx) Term { return next(c2.leave(c)) }
			in.First = true
			return in.hoist(s.Cond, false, func(in Ctx, x Expr) Term {
				in.First = false
				cond := in.check(x, vBool)
				cv := eval(in.Env, cond)
				if b, ok := cv.(VVar); ok && !c.Pure {
					// A proof about b: in each branch, it's about true or false.
					return TIf{cond,
						in.replace(b.Level, VLit{true}).assume(cv, true).inner().stmts(s.Then.List, out),
						in.replace(b.Level, VLit{false}).assume(cv, false).inner().stmts(s.Else, out)}
				}
				if is, ok := cv.(VLit); ok && (in.Twice || in.Erased) { // the other branch never runs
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
	panic(fmt.Sprintf("stmts: %T", list[0]))
}

// label is a name for a loop, a switch or a select.
type label struct {
	name      string
	end, next func(Ctx) Term
}

// labelled notes what break and continue do with the label of a loop.
func (c Ctx) labelled(name string) Ctx {
	if name != "" {
		c.Labels = append(c.Labels[:len(c.Labels):len(c.Labels)], label{name, c.Break, c.Continue})
	}
	return c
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
	c.Scope, c.Break, c.Continue, c.Labels = outer.Scope, outer.Break, outer.Continue, outer.Labels
	return c
}

// block runs list in a new block, which `then` is still part of.
func (c Ctx) block(list []Stmt, then func(Ctx) Term) Term {
	return c.inner().stmts(list, then)
}

func (c Ctx) assign(s *Assign, next func(Ctx) Term) Term {
	if a, ok := s.Values[0].(*TypeAssert); ok && len(s.Values) == 1 && len(s.Names) == 2 {
		return c.hoist(a.X, false, func(c Ctx, x Expr) Term { return c.commaType(s, &TypeAssert{x, a.At, a.Type}, next) })
	}
	if c.Owner && c.hoists(&Tuple{s.Values}) {
		if len(s.Values) == 1 {
			return c.hoist(s.Values[0], true, func(c Ctx, x Expr) Term {
				if _, known := x.(*Known); !known && c.effectful(x) {
					return c.assignEffect(&Assign{At: s.At, Define: s.Define, Names: s.Names, Values: []Expr{x}, Type: s.Type}, next)
				}
				return c.assignPlain(&Assign{At: s.At, Define: s.Define, Names: s.Names, Values: []Expr{x}, Type: s.Type}, next)
			})
		}
		return c.hoistAll(s.Values, func(c Ctx, es []Expr) Term {
			return c.assignPlain(&Assign{At: s.At, Define: s.Define, Names: s.Names, Values: es, Type: s.Type}, next)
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
			if s.Type != nil {
				t, _ := c.typ(s.Type)
				c.check(s.Values[i], eval(c.Env, t))
			} else {
				c.peek(s.Values[i])
			}
			continue
		}
		v := c.target(id, s.Define)
		value := c.named(s.Values[i])
		if appended(value) != nil && !s.Define {
			var known Ctx
			known, value = c.appendTo(id, value)
			out.Facts = append(out.Facts[:len(out.Facts):len(out.Facts)], known.Facts[len(c.Facts):]...)
		}
		if _, ok := value.(*Known); ok {
			c.Named = true // a call just gave it, and this is who gets it
		}
		v.New = isNew(s.Values[i]) || appended(s.Values[i]) != nil
		var t Term
		if s.Define {
			v.ID = out.level()
			if s.Type != nil {
				ty, _ := c.typ(s.Type)
				v.Type = eval(c.Env, ty)
				t = c.check(value, v.Type)
			} else {
				t, v.Type = c.infer(value)
			}
		} else {
			t = c.check(value, v.Type)
			if i := c.find(eval(c.Env, t)); isFunc(v.Type) && i >= 0 && c.isState(c.Held[i]) {
				fail(id.At, "this func has variables of its own, so only one can have it, and it can't go to a variable that is there already. Use a new one, with :=")
			}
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
		if v := c.Boxes[id]; old >= 0 && c.Locals[old].ID >= c.Scope && (v == nil || v.into == nil) {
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
	l.Impure = isFunc(l.Type)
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
				if s.Box { // it's the memory that changes
				} else if !s.Define || len(s.Names) > 1 && declared[id.Name] { // x, err := also changes an err that is there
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
		case *Const:
			declared[s.Name.Name] = true
		case *runLit:
			ids = append(ids, assigned(s.Lit.Body.List, names(s.Lit.Type.Params)...)...)
		case *Breakable:
			ids = append(ids, assigned(s.Body.List)...)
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
	var ways []*way
	if s.Until != nil {
		fail(s.Until.Pos(), "until is for a checked func. This loop has to end by itself: say decreases")
	} else if s.Decreases != nil {
		t := round.check(s.Decreases, vInt)
		was := eval(round.Env, t)
		ways = append(ways, &way{holds: func(c2 Ctx) bool {
			return c2.proves(prim("<", eval(with(c2), t), was)) && c2.proves(prim("<=", VLit{int64(0)}, was))
		}})
	} else {
		after := false
		round.closer(s.Cond, func(c Ctx, l, r Expr) (Value, Value, Value) {
			lt, rt, ty := round.numbers(l, r)
			if !after {
				return eval(round.Env, lt), eval(round.Env, rt), ty
			}
			return eval(with(c), lt), eval(with(c), rt), ty
		}, func(f func(Ctx) Value) {
			ways = append(ways, &way{holds: func(c2 Ctx) bool { return c2.proves(f(c2)) }})
		})
		after = true
	}

	// again is the end of a round. The invariants must be true once more, and
	// something must have moved towards the end.
	again := func(c2 Ctx) Term {
		for i, t := range invs {
			c2.mustProve(s.Invariants[i].Pos(), "that a round of the loop keeps this invariant", eval(with(c2), t))
		}
		some := false // the same reason has to be there after every round
		for _, w := range ways {
			w.no = w.no || !w.holds(c2)
			some = some || !w.no
		}
		if !some {
			at := s.At
			if s.Decreases != nil {
				at = s.Decreases.Pos()
			}
			why := "nothing in its condition gets closer to stopping it"
			if s.Decreases != nil {
				why = "this doesn't always decrease, or may be negative"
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
	round = round.labelled(s.Label)

	step := TIf{cond, round.stmts(s.Body.List, round.Continue), after(top.assume(cv, false))}

	lambda := func(body Term) Term {
		for i := len(vars) - 1; i >= 0; i-- {
			body = TLam{c.Locals[c.current(vars[i])].Name, body}
		}
		return TLam{"self", body}
	}
	loop := TLoop{N: len(vars), Cond: lambda(cond), Step: lambda(step)}
	if c.Self != nil {
		loop.G = c.Self.G
		for i := range c.Self.Arity {
			loop.Of = append(loop.Of, TVar{len(c.Locals) - 1 - i})
		}
	}
	var t Term = loop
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
	if isString(ty) {
		return c.rangeString(s, eval(c.Env, t), next)
	}
	if !isNum(ty) {
		if p, ok := ty.(VPrim); !ok || !isList(p) {
			fail(s.Over.Pos(), "range needs a slice, an array, a map, a string, a channel or an int, but this has type %s", c.show(ty))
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
	var from Expr = zero
	if isNum(ty) {
		from = &Known{at, VLit{int64(0)}, ty} // the key has the same type
	}
	loop.Cond = bin(key, token.LSS, end)
	loop.Post = &Assign{At: at, Names: []*Ident{key}, Values: []Expr{bin(key, token.ADD, &Num{at, 1})}}
	loop.Invariants = append([]Expr{bin(bin(zero, token.LEQ, key), token.LAND,
		bin(bin(key, token.LEQ, end), token.LOR, bin(key, token.EQL, zero)))}, s.Loop.Invariants...)
	// If elements are written to through the value, over has to be another name for the slice.
	if s.Value != nil && isSlice(ty) && lends(ty.(VPrim).Args[0]) && c.Owner && isPlace(s.Over) && c.writesTo(s.Value.Name, map[string]bool{}) {
		in := c.inner().shareSlice(over, s.Over, s.Over)
		loop.Init = &Assign{At: at, Define: true, Names: []*Ident{key}, Values: []Expr{from}}
		return in.stmts([]Stmt{&loop}, func(c2 Ctx) Term { return next(c2.leave(c)) })
	}
	loop.Init = &Assign{At: at, Define: true, Names: []*Ident{over, key}, Values: []Expr{&Known{s.Over.Pos(), eval(c.Env, t), ty}, from}}
	return c.stmts([]Stmt{&loop}, next)
}
