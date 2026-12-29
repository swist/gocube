package main

// apply.go: server-side apply, for settles.
//
//	r.Patch(ctx, want, client.Apply, client.FieldOwner("website"), client.ForceOwnership)
//
// The server makes the object if it isn't there. If it is, then it only changes the fields that want
// has. A field that is zero isn't sent, so what it is afterwards is up to others: nothing is known
// about it here. The same goes for a list, because the server may add what others put in it.

// isClientVar reports whether v is this var of the package client.
func (c Ctx) isClientVar(v Value, name string) bool {
	for full, g := range c.Globals {
		if path, own := c.origin(full); path == clientPath && own == name && g.Val != nil && equal(c.level(), g.Val, v) {
			return true
		}
	}
	return false
}

// canApply reports what makes the server refuse this for ever.
func (c Ctx) canApply(w *change, what string) {
	if w.field < 0 || what != "Patch" {
		fail(w.at, "with settles, client.Apply only works for objects that this controller makes for now, and not for the %s", w.ty.D.Name)
	}
	for _, n := range []string{"Kind", "APIVersion"} {
		if v, t := part(w.obj, w.ty, "TypeMeta", n); v == nil || !hasLetters(v) && !c.proves(negate(sameKey(t, v, VLit{""}))) {
			fail(w.at, "client.Apply sends this %s as it is, and the server refuses it without a kind. Set TypeMeta: metav1.TypeMeta{APIVersion: ..., Kind: ...}", w.ty.D.Name)
		}
	}
	if v, t := part(w.obj, w.ty, "ObjectMeta", "ResourceVersion"); v != nil && !c.proves(sameKey(t, v, VLit{""})) {
		fail(w.at, "this %s may come from the server, and that refuses client.Apply for it. Make a new one that only has the fields that this controller decides about", w.ty.D.Name)
	}
	force, owner := false, false
	if n, ok := prim("len", c.Args[4]).(VLit); ok {
		for i := range n.V.(int64) {
			o := prim("at", c.Args[4], VLit{i})
			force = force || c.isClientVar(o, "ForceOwnership")
			if b, ok := o.(VPrim); ok && b.Op == "boxed" {
				tag, _ := textOf(b.Args[0])
				owner = owner || tag == "client.FieldOwner"
			}
		}
	}
	if !owner {
		fail(w.at, `the server refuses client.Apply without an owner for the fields. Add client.FieldOwner("...")`)
	}
	if !force {
		fail(w.at, "if something else has set one of these fields, then this fails in every run. Add client.ForceOwnership")
	}
}

// applied is what obj says about the object after the server has applied it. All the rest is unknown.
func (c Ctx) applied(obj, ty Value) (Ctx, Value) {
	obj = original(obj)
	c, v := c.appliedPart(obj, ty)
	from, _ := part(obj, ty, "ObjectMeta", "OwnerReferences")
	to, _ := part(v, ty, "ObjectMeta", "OwnerReferences")
	if uid, _ := part(c.World.desired, c.World.site, "ObjectMeta", "UID"); from != nil && to != nil && uid != nil {
		c = c.assume(implies(controlled(from, uid), controlled(to, uid)), true) // the server allows one controller
	}
	return c, with(v, ty, VLit{""}, "ObjectMeta", "ResourceVersion")
}

func (c Ctx) appliedPart(obj, ty Value) (Ctx, Value) {
	if t, ok := ty.(VData); ok && t.D.Struct {
		con := VCon{C: t.D.Cons[0], Params: t.Args}
		for i, f := range t.D.Cons[0].Fields {
			var v Value
			c, v = c.appliedPart(original(structField(t.D, t.Args, i, obj)), eval(t.Args, f))
			con.Args = append(con.Args, v)
		}
		return c, con
	}
	c = c.hidden("(applied)", ty)
	some := c.Env[c.level()-1]
	t, ok := ty.(VPrim)
	switch {
	case !ok:
	case t.Op == "bool":
		return c, fieldIf(obj, obj, some, ty)
	case t.Op == "string":
		return c, fieldIf(prim("same", obj, VLit{""}), some, obj, ty)
	case isNum(t):
		return c, fieldIf(prim("==", obj, VLit{int64(0)}), some, obj, ty)
	case t.Op == fixedPtr && simple(t.Args[0]):
		return c, fieldIf(prim("same", obj, null(ty)), some, obj, ty)
	case isMap(ty) && simple(t.Args[1]):
		c = c.assume(VPrim{Op: "every", Args: []Value{obj, VLam{"key", func(k Value) Value {
			return VLam{"value", func(v Value) Value {
				return both(prim("has", some, k, t.Args[0]), sameKey(t.Args[1], prim("get", some, k, t.Args[0]), v))
			}}
		}}, t.Args[0], VLit{true}}}, true)
	}
	return c, some
}
