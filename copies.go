package main

// copies.go: deep copies, as the API server and its cache give them.
//
// Whoever reads an object from the cluster gets one with pointers of its own. What they point to
// is the same, but the pointers aren't, so site.Spec.Replicas == deploy.Spec.Replicas is never
// known to be true. In the theory that's
//
//	copied(v, n, T)    v, which has type T, as copy number n of it
//
// It moves inwards when somebody looks at a part, and it's gone at whatever has no pointers.

// hasPointer reports whether a deep copy of a ty can differ from the original.
func hasPointer(ty Value, seen ...*Data) bool {
	switch t := ty.(type) {
	case VPrim:
		if isPointer(t) || isFixed(t) || isIface(t) {
			return true
		}
		if t.Op == "[]" || t.Op == "map" || t.Op == "array" {
			return hasPointer(t.Args[0], seen...) || t.Op == "map" && hasPointer(t.Args[1], seen...)
		}
	case VData:
		for _, d := range seen {
			if d == t.D {
				return false
			}
		}
		seen = append(seen[:len(seen):len(seen)], t.D)
		for _, con := range t.D.Cons {
			for _, f := range con.Fields {
				if !t.D.Struct || hasPointer(eval(t.Args, f), seen...) {
					return true
				}
			}
		}
	}
	return false
}

func isCopy(v Value) (VPrim, bool) {
	p, ok := v.(VPrim)
	return p, ok && p.Op == "copied"
}

func copyOf(v, n, ty Value) Value {
	if !hasPointer(ty) {
		return v
	}
	switch x := v.(type) {
	case VIf:
		return choose(x.Cond, func() Value { return copyOf(x.Then, n, ty) }, func() Value { return copyOf(x.Else, n, ty) })
	case VCon:
		if d, ok := ty.(VData); ok && x.C.D.Struct {
			args := make([]Value, len(x.Args))
			for i, a := range x.Args {
				args[i] = copyOf(a, n, eval(d.Args, x.C.Fields[i]))
			}
			x.Args = args
			return x
		}
	case VPrim:
		switch x.Op {
		case "copied":
			v = x.Args[0]
		case "nil", "none", "empty":
			return v
		}
	}
	return VPrim{Op: "copied", Args: []Value{v, n, ty}}
}

// original undoes copyOf, to compare what two objects say.
func original(v Value) Value {
	each := func(vs []Value) []Value {
		out := make([]Value, len(vs))
		for i, v := range vs {
			out[i] = original(v)
		}
		return out
	}
	switch x := v.(type) {
	case VIf:
		return choose(original(x.Cond), func() Value { return original(x.Then) }, func() Value { return original(x.Else) })
	case VCon:
		x.Args = each(x.Args)
		return x
	case VElim:
		if x.D.Struct {
			return elim(x, original(x.X))
		}
	case VPrim:
		if x.Op == "copied" {
			return original(x.Args[0])
		}
		if x.Op == "at" || x.Op == "get" || x.Op == "put" || x.Op == "del" || x.Op == "frozen" {
			return prim(x.Op, each(x.Args)...)
		}
	}
	return v
}

// copyPrim works out an operation on a copy, or returns nil if there is nothing to do.
func copyPrim(op string, args []Value) Value {
	switch op {
	case "copied":
		return copyOf(args[0], args[1], args[2])
	case "len", "at", "has", "get", "made", "frozen":
		x, ok := isCopy(args[0])
		if !ok {
			return nil
		}
		inner := append([]Value{x.Args[0]}, args[1:]...)
		if op == "len" || op == "has" || op == "made" {
			return prim(op, inner...)
		}
		ty := x.Args[2].(VPrim)
		return copyOf(prim(op, inner...), x.Args[1], ty.Args[map[bool]int{true: 1}[ty.Op == "map"]])
	case "same":
		for k := range min(2, len(args)) {
			x, ok := isCopy(args[k])
			if y, isPrim := args[1-k].(VPrim); ok && isPrim && (y.Op == "nil" || y.Op == "none") {
				inner := append([]Value(nil), args...)
				inner[k] = x.Args[0]
				return prim(op, inner...)
			}
		}
	}
	return nil
}
