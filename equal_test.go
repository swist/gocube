package main

import (
	"strings"
	"testing"
)

// Two slices are equal if they have the same length and the same elements.
func TestEqualSlices(t *testing.T) {
	loop := func(elem, before, test, after string) string {
		return `checked func Same(a, b []` + elem + `) bool ensures !result || a == b { ` + before +
			` for i := range a invariant every(a, func(j int, x ` + elem + `) bool { return i <= j || x == b[j] }) { if ` + test + ` { return false } }; ` + after + ` }`
	}
	short := "if len(a) != len(b) { return false };"
	good := map[string]string{
		"ints":     loop("int", short, "a[i] != b[i]", "return true"),
		"strings":  loop("string", short, "a[i] != b[i]", "return true"),
		"pointers": "pure type T struct { N int }\n" + loop("*T", short, "a[i] != b[i]", "return true"),
		"both ways": `checked func Same(a, b []int) bool ensures result == (a == b) { if len(a) != len(b) { return false }
			for i := range a invariant every(a, func(j, x int) bool { return i <= j || x == b[j] }) { if a[i] != b[i] { return false } }; return true }`,
		"one element":         `checked func F(a, b []int) requires len(a) == 1 && len(b) == 1 && a[0] == b[0] ensures a == b { }`,
		"structs":             "pure type P struct { X, Y int }\n" + `checked func F(a, b []P) requires len(a) == 1 && len(b) == 1 && a[0].X == b[0].X && a[0].Y == b[0].Y ensures a == b { }`,
		"in a struct":         "pure type P struct { Xs []int; N int }\n" + `checked func F(a, b P) requires len(a.Xs) == 1 && len(b.Xs) == 1 && a.Xs[0] == b.Xs[0] && a.N == b.N ensures a == b { }`,
		"slice in each":       "pure type P struct { Xs []int }\n" + `checked func F(a, b []P) requires len(a) == 1 && len(b) == 1 && a[0].Xs == b[0].Xs ensures a == b { }`,
		"trusted, from a map": "trusted type T\ntrusted pure func (t *T) size() int\n" + `checked func F(m, n map[string]*T, k string) requires m == n && m[k].size() == 3 ensures n[k].size() == 3 { }`,
		"loop forever":        `checked func F(n int) int ensures result == 3 { x := 3; for invariant x == 3 decreases n { if n < x { break }; n -= 1 }; return x }`,
	}
	for name, src := range good {
		if _, _, err := process("t.cube", []byte("package p\n"+src)); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
	bad := map[string]string{
		"no lengths":       loop("int", "if len(b) < len(a) { return false };", "a[i] != b[i]", "return true"),
		"wrong way":        loop("int", short, "a[i] == b[i]", "return true"),
		"no loop":          `checked func F(a, b []int) requires len(a) == len(b) ensures a == b { }`,
		"one element":      `checked func F(a, b []int) requires len(a) == 2 && len(b) == 2 && a[0] == b[0] ensures a == b { }`,
		"one of many":      `checked func F(a, b []int, i int) requires len(a) == len(b) && 0 <= i && i < len(a) && a[i] == b[i] ensures a == b { }`,
		"all but the last": `checked func F(a, b []int) requires len(a) == len(b) && every(a, func(j, x int) bool { return len(a) - 1 <= j || x == b[j] }) ensures a == b { }`,
		"one field":        "pure type P struct { X, Y int }\n" + `checked func F(a, b []P) requires len(a) == 1 && len(b) == 1 && a[0].X == b[0].X ensures a == b { }`,
		"written":          `checked func F(a []int) preserves owns(a) requires 0 < len(a) ensures a == old(a) { a[0] = 1 }`,
		"slice in each":    "pure type P struct { Xs []int }\n" + `checked func F(a, b []P) requires len(a) == 1 && len(b) == 1 && len(a[0].Xs) == len(b[0].Xs) ensures a == b { }`,
		"unequal":          `checked func F(a, b []int) requires a != b ensures false { }`,
		"unequal but long": `checked func F(a, b []int) requires len(a) == len(b) && a != b ensures len(a) == 1 { }`,
	}
	for name, src := range bad {
		if _, _, err := process("t.cube", []byte("package p\n"+src)); err == nil || !strings.Contains(err.Error(), "can't prove") {
			t.Errorf("%s: wrong error: %v", name, err)
		}
	}
}
