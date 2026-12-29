package main

// cancel.go: contexts that end because somebody calls cancel().
//
//	trusted func context.WithCancel(parent context.Context) (ctx context.Context, cancel context.CancelFunc)
//		ensures owns(cancel) && (!ends(cancel) || ends(ctx)) && (!ends(parent) || ends(ctx))
//
//	ctx, cancel := context.WithCancel(parent)
//	defer cancel()
//
// To wait for ctx is like waiting until a channel is closed: somebody has to do it, and has
// to get there. So hangs.go can look for them in the same way. owns(cancel) is the duty to
// call cancel, as owns(ch) is the duty to close ch, and it moves in the same ways: to a func
// that requires it, to a goroutine that uses it, or with a struct.
//
// There are two differences. Calling cancel twice is fine, so anybody may call it, also
// without the duty. And a goroutine only takes the duty if it surely calls cancel. If it
// only does so after an error, then the duty stays where it was.
//
// ends(cancel) means that cancel is called some time. So the contract above says who ends
// ctx: whoever owns cancel, or whoever ends parent. One of them is enough. Everything that
// ends with ctx, such as ctx.Done(), says so with ends too:
//
//	trusted pure func (ctx context.Context) Done() <-chan struct{}
//		ensures !ends(ctx) || ends(result)
//
// In the list of what is held, the duty is a cell like that of a channel.

import (
	"fmt"
	"go/token"
	"slices"
	"strings"
)

// link says that name ends if one of by does.
type link struct {
	name string
	by   []string
}

// mayEnd reports whether ends(x) or ended(x) says something about values of this type,
// other than channels.
func (c Ctx) mayEnd(ty Value) bool {
	p, ok := ty.(VPrim)
	if !ok || len(p.Args) > 0 {
		return false
	}
	if i := c.Ifaces[ifaceName(ty)]; i != nil {
		return c.Enders[i.Name] || slices.ContainsFunc(c.embedded(i), c.mayEnd)
	}
	name, ok := strings.CutPrefix(p.Op, opaque)
	return ok && c.Enders[name]
}

// ending lists the types that some contract uses with ends or ended.
func (ck *Checker) ending(decls []*Decl) {
	if ck.Enders == nil {
		ck.Enders = map[string]bool{}
	}
	for _, d := range decls {
		types := map[string]Expr{}
		for _, p := range d.Params {
			types[p.Name] = p.Type
		}
		for i, n := range resultNames(d) {
			types[n] = d.Results[i].Type
		}
		for _, e := range slices.Concat(d.Requires, d.Ensures) {
			visit(e, func(n any) {
				if x := aboutEnd(n); x != nil {
					if t := typeText(types[x.Name]); t != "" {
						ck.Enders[t] = true
					} else if k, ok := types[x.Name].(*Known); ok { // self
						ck.Enders[ifaceName(k.V)] = true
					}
				}
			})
		}
	}
}

// typeText is the name of a type if it's just that, such as context.Context.
func typeText(e Expr) string {
	switch t := e.(type) {
	case *Ident:
		return t.Name
	case *Sel:
		if pkg, ok := t.X.(*Ident); ok {
			return pkg.Name + "." + t.Name
		}
	}
	return ""
}

// aboutEnd gives x if n is ends(x) or ended(x).
func aboutEnd(n any) *Ident {
	call, ok := n.(*Call)
	if !ok || call.Bracket || len(call.Args) != 1 {
		return nil
	}
	if f, ok := call.Fn.(*Ident); !ok || f.Name != "ends" && f.Name != "ended" {
		return nil
	}
	x, _ := call.Args[0].(*Ident)
	return x
}

// hasName reports whether hangs.go has names for values of this type.
func (c Ctx) hasName(ty Value) bool { return isChan(ty) || c.mayEnd(ty) }

// duty is the type of the cell for owns(cancel).
var duty = prim("open", emptyStruct, VLit{"cancel"})

func isDuty(ty Value) bool { return isOpen(ty) && len(ty.(VPrim).Args) == 2 }

// endedBy lists the names that x surely ends with. A name that another one leads to comes
// before that one, so the first is the nearest.
func (c Ctx) endedBy(x Value) (names []string) {
	var found []Value
	for _, n := range slices.Backward(c.Chans) { // the last ones first, because they say more
		if equal(c.level(), n.ch, x) || slices.Contains(names, n.name) || !c.proves(implies(prim("ends", n.ch), prim("ends", x))) {
			continue
		}
		at := len(found)
		for i, f := range found {
			if c.proves(implies(prim("ends", f), prim("ends", n.ch))) {
				at = i
				break
			}
		}
		// n ends if found[at] does, so it's nearer to x.
		found, names = slices.Insert(found, at, n.ch), slices.Insert(names, at, n.name)
	}
	return names
}

// linked notes who ends x, which has just been given this name by a call. said says that
// nothing else can tell: it comes from a trusted func.
func (c Ctx) linked(at token.Pos, x Value, name string, said bool) {
	if !c.logging() || c.surelyEnds(x) || c.proves(VLit{false}) {
		return
	}
	if c.find(x) >= 0 {
		return // we end it ourselves
	}
	log := c.Thread.log
	by := c.endedBy(x)
	if len(by) > 0 {
		if !said { // what the func does may be enough
			by = append([]string{""}, by...)
		}
		log.links = append(log.links, link{name, by})
	} else if said {
		log.undone = append(log.undone, undone{name, notKnown, at, c.Thread.who, nil, nil})
	}
}

// saysEnds reports whether a contract says when the result called name ends.
func saysEnds(es []Expr, name string) (found bool) {
	for _, e := range es {
		visit(e, func(n any) {
			x := aboutEnd(n)
			found = found || x != nil && x.Name == name && n.(*Call).Fn.(*Ident).Name == "ends"
		})
	}
	return found
}

// keeps notes that a field of a struct now has x in it.
func (c Ctx) keeps(d *Data, field string, ty, x Value) {
	if c.Spec || !c.logging() || !c.mayEnd(ty) || c.surelyEnds(x) || equal(c.level(), x, null(ty)) || c.proves(VLit{false}) {
		return
	}
	in, name := "in "+d.Name+"."+field, c.nameOf(x)
	if name == in {
		return
	}
	log := c.Thread.log
	log.show[in], log.ends[in] = field+" of "+d.Name, true
	log.same = append(log.same, [2]string{name, in})
}

// madeOutside notes that a trusted func made the struct x, or one that x points to. Nobody
// knows who ends what is in it, unless its contract says that it ends.
func (c Ctx) madeOutside(at token.Pos, ty, x Value) {
	if isPointer(ty) {
		i := c.find(x)
		if ty = ty.(VPrim).Args[0]; i >= 0 {
			x = c.Held[i].Val
		} else {
			x = nil
		}
	}
	d, ok := ty.(VData)
	if !ok || !d.D.Struct || !c.logging() {
		return
	}
	for i, n := range d.D.Names {
		if !c.mayEnd(eval(d.Args, d.D.Cons[0].Fields[i])) || x != nil && c.surelyEnds(structField(d.D, d.Args, i, x)) {
			continue
		}
		log, in := c.Thread.log, "in "+d.D.Name+"."+n
		log.show[in], log.ends[in] = n+" of "+d.D.Name, true
		log.undone = append(log.undone, undone{in, notKnown, at, c.Thread.who, nil, nil})
	}
}

// fieldName is the name of whatever is in this field, for any struct of its type.
func (c Ctx) fieldName(x Value) string {
	v, ok := x.(VElim)
	if !ok || v.Field == 0 || !v.D.Struct || !c.mayEnd(eval(v.Params, v.D.Cons[0].Fields[v.Field-1])) {
		return unknownChan
	}
	name := v.D.Names[v.Field-1]
	in := "in " + v.D.Name + "." + name
	if c.logging() {
		c.Thread.log.show[in], c.Thread.log.ends[in] = name+" of "+v.D.Name, true
	}
	return in
}

// cancelFunc recognises x() for an x that a trusted func made, and gives x.
func (c Ctx) cancelFunc(e Expr) (x Value, ty Value) {
	call, ok := e.(*Call)
	if !ok || call.Bracket || len(call.Args) > 0 {
		return nil, nil
	}
	switch f := call.Fn.(type) {
	case *Ident:
		if c.lookup(f.Name) < 0 {
			return nil, nil
		}
	case *Sel:
		if c.qualified(f) != nil {
			return nil, nil
		}
	default:
		return nil, nil
	}
	if sel, ok := call.Fn.(*Sel); ok && c.effectful(sel.X) {
		return nil, nil // it's given a name first
	}
	if m := c.method(call); m != call {
		return nil, nil
	}
	quiet := c
	quiet.Uses, quiet.Need = nil, nil
	if try(func() { _, ty = quiet.peek(call.Fn) }) != nil || !c.mayEnd(ty) {
		return nil, nil
	}
	t, ty := c.infer(call.Fn)
	return eval(c.Env, t), ty
}

// cancels handles cancel(). It's done after that, even if others call it again.
func (c Ctx) cancels(at token.Pos, x, ty Value) Ctx {
	if !c.Owner {
		fail(at, "only a checked func can call this")
	}
	if i := c.find(x); i >= 0 {
		c.used(c.Held[i], true)
		c.Held = append(append([]cell(nil), c.Held[:i]...), c.Held[i+1:]...)
	} else {
		c.mustProve(at, "that "+c.show(x)+" isn't nil", negate(prim("same", x, null(ty))))
	}
	return c.assume(prim("ends", x), true)
}

// surelyCancel is for the end of what a goroutine does. It takes the duty to call a cancel
// func from the code around it only if it always calls that. ends has what it held at each
// of its ends. kept says which duties the code around it needs for the next round of a loop.
func surelyCancel(held []cell, ends [][]cell, uses map[int]bool) {
	for _, m := range held {
		if _, used := uses[m.ID]; !used || !isDuty(m.Type) {
			continue
		}
		left := func(end []cell) bool {
			return slices.ContainsFunc(end, func(o cell) bool { return o.ID == m.ID })
		}
		if m.Kept || len(ends) == 0 || slices.ContainsFunc(ends, left) {
			delete(uses, m.ID)
		}
	}
}

// keepDuties marks the duties that are there before a loop. A round doesn't fulfil them for
// good, because the next one can't know that. was undoes that after the loop.
func keepDuties(held []cell) []cell {
	held = slices.Clone(held)
	for i, m := range held {
		held[i].Kept = m.Kept || isDuty(m.Type)
	}
	return held
}

func (c Ctx) dutiesAsBefore(before []cell) Ctx {
	c.Held = slices.Clone(c.Held)
	for i, m := range c.Held {
		for _, b := range before {
			if b.ID == m.ID {
				c.Held[i].Kept = b.Kept
			}
		}
	}
	return c
}

// noDuty reports that nothing says who has to call x.
func (c Ctx) noDuty(at token.Pos, x Value, what string) {
	fail(at, "can't prove %s\n    either it was called already, or somebody else has to do it. If the caller hands it over, say so: requires owns(%s)", what, c.show(x))
}

func (g *graph) isEnder(of string) bool {
	if g.log.ends[of] {
		return true
	}
	for a := range g.up {
		if g.log.ends[a] && g.root(a) == g.root(of) {
			return true
		}
	}
	return false
}

func endHint(goal string) string {
	if !strings.HasPrefix(goal, "ends(") {
		return ""
	}
	return "\n    requires ends(...) is for what ends by itself, for example after a timeout. If somebody has to call cancel(), leave it out: the checker looks for who does"
}

func linkKey(l link) string { return fmt.Sprint(l.name, " by ", strings.Join(l.by, ",")) }
