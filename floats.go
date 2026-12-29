package main

// floats.go: float32, float64 and complex numbers.
//
// The checker knows what +, -, * and / give for constants, and that the same operation on
// the same numbers gives the same result. It knows next to nothing else: x + y - y may
// differ from x, so that isn't a gap. What it does know is order: if x < y and y < z, then
// x < z.
//
// There are two kinds of equal. NaN isn't == to itself, and 0 is == to -0. So == in code is
// a question of its own. In a contract, as for slices, == says that it's the same value.
//
// Go may work out x*y + z in one go, without rounding x*y, and it can choose that anew each
// time. So for a sum with a product in it, nothing is known, not even that doing it twice
// gives the same. float64(x*y) + z always rounds.

import (
	"go/token"
	"math"
	"strings"
)

func isFloat(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && (p.Op == "float64" || p.Op == "float32") && len(p.Args) == 0
}

func isComplex(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && (p.Op == "complex128" || p.Op == "complex64") && len(p.Args) == 0
}

func isString(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && p.Op == "string" && len(p.Args) == 0
}

// floatPrim works out:
//
//	f+ f- f* f/  fneg       a third argument makes a result unlike any other
//	f< f<= f==              Go's comparisons
//	f32 f64                 round
//	float ufloat            from an int, or from a uint
//	c+ c- c* c/ cneg c==    complex numbers
func floatPrim(op string, args []Value) Value {
	switch op {
	case "f+", "f-", "f*", "f/", "fneg", "f<", "f<=", "f==", "f32", "f64", "float", "ufloat", "c+", "c-", "c*", "c/", "cneg", "c==":
	default:
		return nil
	}
	for k := range args {
		if c, ok := args[k].(VIf); ok {
			in := func(v Value) func() Value {
				return func() Value {
					inner := append([]Value(nil), args...)
					inner[k] = v
					return prim(op, inner...)
				}
			}
			return choose(c.Cond, in(c.Then), in(c.Else))
		}
	}
	stay := VPrim{Op: op, Args: args}
	if op == "float" || op == "ufloat" {
		if l, ok := args[0].(VLit); ok {
			if n := l.V.(int64); n < 1<<53 && (n >= 0 || op == "float" && n > -1<<53) {
				return VLit{float64(n)}
			}
		}
		return stay
	}
	var xs [2]float64
	for i, a := range args[:min(2, len(args))] {
		l, ok := a.(VLit)
		if !ok {
			if p, isPrim := a.(VPrim); op == "f64" && !(isPrim && product(p)) {
				return a // it's rounded already
			}
			return stay
		}
		if xs[i], ok = l.V.(float64); !ok {
			return stay // complex
		}
	}
	x, y := xs[0], xs[1]
	var out float64
	switch op {
	case "f<":
		return VLit{x < y}
	case "f<=":
		return VLit{x <= y}
	case "f==":
		return VLit{x == y}
	case "f64":
		return args[0]
	case "f32":
		out = float64(float32(x))
	case "f+":
		out = x + y
	case "f-":
		out = x - y
	case "f*":
		out = x * y
	case "f/":
		out = x / y
	default:
		return stay
	}
	// 0 may be -0, which looks the same here. NaN and infinity aren't constants.
	if out == 0 || math.IsNaN(out) || math.IsInf(out, 0) {
		return stay
	}
	return VLit{out}
}

// product reports whether p is x*y, or -(x*y), and hasn't been rounded.
func product(p VPrim) bool {
	if p.Op == "fneg" || p.Op == "f32" {
		q, ok := p.Args[0].(VPrim)
		return ok && product(q)
	}
	return p.Op == "f*"
}

// floatOp gives l op r for floats or complex numbers.
func (c Ctx) floatOp(at token.Pos, op token.Token, l, r Term, ty Value) Term {
	args := []Term{l, r}
	if isComplex(ty) {
		return TPrim{Op: "c" + op.String(), Args: args}
	}
	if op == token.ADD || op == token.SUB {
		for _, a := range args {
			if p, ok := eval(c.Env, a).(VPrim); ok && product(p) {
				if !c.Owner || c.Spec {
					fail(at, "Go may leave out the rounding of the product here, and then the sum differs a little. Write float64(x*y) around the product to rule that out")
				}
				args = append(args, c.anew())
				break
			}
		}
	}
	var t Term = TPrim{Op: "f" + op.String(), Args: args}
	if ty.(VPrim).Op == "float32" {
		t = TPrim{Op: "f32", Args: []Term{t}}
	}
	return t
}

// anew gives an argument that makes a result unlike any other.
func (c Ctx) anew() Term {
	c.Cells++
	return TLit{int64(c.Cells)}
}

// toFloat handles float64(x), and int(x) for a float x.
func (c Ctx) toFloat(at token.Pos, t Term, from, ty Value) Term {
	switch {
	case isFloat(ty) && isNum(from):
		op := "float"
		if isUnsigned(from) && !cuts(from) || from.(VPrim).Op == "uint32" {
			op = "ufloat"
		}
		t = TPrim{Op: op, Args: []Term{t}}
	case isNum(ty) && isFloat(from):
		if l, ok := eval(c.Env, t).(VLit); ok {
			if x := math.Trunc(l.V.(float64)); x >= 0 && x < 1<<7 || !isUnsigned(ty) && math.Abs(x) < 1<<7 {
				return TLit{int64(x)}
			}
		}
		if !c.Owner || c.Spec {
			fail(at, "if this float doesn't fit in %s, the result is a different one on each machine. So only a checked func can do this", c.show(ty))
		}
		return cut(ty, TPrim{Op: opaque + "whole", Args: []Term{t, c.anew()}})
	}
	if ty.(VPrim).Op == "float32" {
		return TPrim{Op: "f32", Args: []Term{t}}
	}
	return TPrim{Op: "f64", Args: []Term{t}}
}

func showFloat(op string, args []string) (string, bool) {
	switch op {
	case "f32", "f64":
		return "float" + op[1:] + "(" + args[0] + ")", true
	case "float", "ufloat":
		return "float64(" + args[0] + ")", true
	case "fneg", "cneg":
		return "-" + args[0], true
	case "f+", "f-", "f*", "f/", "f<", "f<=", "f==", "c+", "c-", "c*", "c/", "c==":
		return args[0] + " " + strings.TrimLeft(op, "fc") + " " + args[1], true
	}
	return "", false
}

// ---- For the prover

// floatConflict looks for floats that would have to be less than themselves.
func floatConflict(level int, atoms []Fact) bool {
	type edge struct {
		x, y   int
		strict bool
	}
	var vals []Value
	var edges []edge
	number := func(v Value) int {
		for i, w := range vals {
			if equal(level, v, w) {
				return i
			}
		}
		vals = append(vals, v)
		return len(vals) - 1
	}
	each := func(f func(p VPrim, is bool)) {
		for _, a := range atoms {
			if p, ok := a.V.(VPrim); ok && (p.Op == "f<" || p.Op == "f<=" || p.Op == "f==") {
				f(p, a.Is)
			}
		}
	}
	each(func(p VPrim, is bool) { // whatever compares as true isn't NaN
		if !is {
			return
		}
		x, y := number(p.Args[0]), number(p.Args[1])
		edges = append(edges, edge{x, y, p.Op == "f<"})
		if p.Op == "f==" {
			edges = append(edges, edge{y, x, false})
		}
	})
	numbers := len(vals)
	isNumber := func(i int) bool { _, lit := vals[i].(VLit); return lit || i < numbers }
	each(func(p VPrim, is bool) {
		if is {
			return
		}
		x, y := number(p.Args[0]), number(p.Args[1])
		if p.Op != "f==" && isNumber(x) && isNumber(y) {
			edges = append(edges, edge{y, x, p.Op == "f<="})
		}
	})
	if len(edges) == 0 || len(vals) > 40 {
		return false
	}
	for i, v := range vals {
		for j, w := range vals {
			a, ok1 := v.(VLit)
			b, ok2 := w.(VLit)
			if ok1 && ok2 && a.V.(float64) < b.V.(float64) {
				edges = append(edges, edge{i, j, true})
			}
		}
	}
	n := len(vals)
	reach := make([][]int, n) // 1: at most, 2: less
	for i := range reach {
		reach[i] = make([]int, n)
	}
	for _, e := range edges {
		k := 1
		if e.strict {
			k = 2
		}
		reach[e.x][e.y] = max(reach[e.x][e.y], k)
	}
	for k := range n {
		for i := range n {
			for j := range n {
				if a, b := reach[i][k], reach[k][j]; a > 0 && b > 0 {
					reach[i][j] = max(reach[i][j], a, b)
				}
			}
		}
	}
	for i := range n {
		if reach[i][i] == 2 {
			return true
		}
	}
	// x == y is false, although x <= y and y <= x.
	bad := false
	each(func(p VPrim, is bool) {
		if x, y := number(p.Args[0]), number(p.Args[1]); !is && p.Op == "f==" && x < n && y < n {
			bad = bad || reach[x][y] > 0 && reach[y][x] > 0 || x == y && isNumber(x)
		}
	})
	return bad
}
