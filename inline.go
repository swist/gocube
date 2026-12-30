package main

// inline.go: trusted funcs with a body.
//
//	trusted func controllerutil.CreateOrUpdate(ctx context.Context, c client.Client, obj client.Object, f controllerutil.MutateFn) (controllerutil.OperationResult, error) {
//		if err := c.Get(ctx, client.ObjectKeyFromObject(obj), obj); err != nil {
//			...
//		}
//		...
//	}
//
// Some of a library is easier to describe by what it does than by a contract, above all if it calls
// funcs that it gets. So a trusted func can have a body, in ordinary Go. It says: a call of this does
// the same as that. Each call is checked as if the body stood there, with the real arguments, and what
// it needs has to be there. The body itself is erased, because the program calls the real one.
//
// For the same reason, it can use a proof, and look at a proof var.
//
// Nobody compares it with the real one either. It's trusted, as a contract would be.

import "go/token"

// maxInline is how deep such funcs can call each other. One that calls itself never gets to an end.
const maxInline = 20

// byBody reports whether calls of d are checked by its body.
func (d *Decl) byBody() bool { return d != nil && d.Kind == "trusted" && d.Body != nil }

// inline checks a call of such a func.
func (c Ctx) inline(e *Call, g *Global, id *Ident, want []Value, then func(Ctx, []Value) Term) Term {
	d := g.Decl
	call := c.method(e)
	if len(call.Args) != len(d.Params) || e.Spread {
		fail(e.Pos(), "%s takes %s, not %d", id.Name, plural(len(d.Params), "argument"), len(call.Args))
	}
	if c.Inlined >= maxInline {
		fail(e.Pos(), "%s has a body that calls %s again, so this never ends", id.Name, id.Name)
	}
	none := Ctx{Checker: c.Checker}
	k := &closure{scope: &none, lit: &FuncLit{Type: &FuncType{At: d.At, Params: d.Params, Result: &Results{At: d.At, List: resultsOf(d)}}, Body: d.Body}, erased: true}
	ty := g.Type
	for range d.Params {
		pi := ty.(VPi)
		k.params = append(k.params, pi.Dom)
		ty = pi.Cod(VLit{false})
	}
	k.results = results(ty)
	if want != nil && len(want) != len(k.results) {
		fail(e.Pos(), "%s has %s, and %d needed here", id.Name, plural(len(k.results), "result"), len(want))
	}
	k.lits = make([]*closure, len(d.Params))
	var from func(c Ctx, i int, out []Value) Term
	from = func(c Ctx, i int, out []Value) Term {
		if i == len(call.Args) {
			c.Inlined++
			return c.runs(k, e.Pos(), out, func(c Ctx, vals []Value) Term {
				c.Inlined--
				vals = c.fitResults(e, vals, want, k.results)
				c.Last = k.results
				return then(c, vals)
			})
		}
		a := call.Args[i]
		if lends(k.params[i]) {
			fail(a.Pos(), "%s is checked by its body, and that can't have a slice or a map as a parameter for now", id.Name)
		}
		if isFunc(k.params[i]) {
			lit := c.litOf(a)
			if lit == nil {
				fail(a.Pos(), "%s is checked by its body, so this has to be a func literal, or the name of a checked func", id.Name)
			}
			scope := c
			k.lits[i] = c.closure(lit, &scope)
			return from(c, i+1, append(out[:i:i], VPrim{Op: opaque + d.Params[i].Name}))
		}
		if isIface(k.params[i]) {
			in := c
			in.Lending = true
			return from(c, i+1, append(out[:i:i], eval(c.Env, in.arg(argument{Expr: a}, k.params[i]))))
		}
		return c.effect(c.named(a), k.params[i], func(c Ctx, t Term, _ Value) Term {
			return from(c, i+1, append(out[:i:i], eval(c.Env, t)))
		})
	}
	return from(c, 0, nil)
}

// bodyFits makes sure that such a func can be checked in this way.
func (d *Decl) bodyFits(at token.Pos) {
	switch {
	case d.Pure:
		fail(at, "a trusted pure func can't have a body. If there is one, it doesn't have to be trusted")
	case len(d.TParams) > 0:
		fail(at, "a trusted func with type parameters can't have a body for now")
	case d.Any || d.Rest:
		fail(at, "a trusted func with ... at the end can't have a body for now")
	case len(d.Requires)+len(d.Ensures) > 0:
		fail(at, "a trusted func has a contract or a body. With a body, each call is checked as if that stood there")
	}
	for _, p := range d.Params {
		if p.Name == "" || p.Name == "_" {
			fail(at, "give all parameters a name")
		}
	}
}

func resultsOf(d *Decl) []Param {
	var out []Param
	for _, r := range d.Results {
		out = append(out, Param{Name: "_", Type: r.Type, Text: r.Text})
	}
	return out
}
