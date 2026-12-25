package main

import (
	"strings"
	"testing"
)

const switchGo = `package p
import "errors"
trusted func errors.New(text string) error ensures err != nil
trusted type Color int
trusted var Red Color ensures Red == 0
trusted var Blue Color ensures Blue == 1
trusted pure func shade(c Color) int
type Color int
const (Red Color = iota; Blue)
func shade(c Color) int { return int(c) }
`

func TestSwitch(t *testing.T) {
	for name, src := range map[string]string{
		"values":        `checked func F(n int) int ensures (result == 5) == (n == 1) { switch n { case 1: return 5; case 2, 3: return 6; default: return 7 } }`,
		"pure":          `pure func F(n int) int ensures 0 <= result { switch n { case 1: return 5; default: return 0 } }`,
		"no default":    `checked func F(n int) int ensures result == 0 || n == 1 { switch n { case 1: return 5 }; return 0 }`,
		"default first": `checked func F(n int) int ensures result == n || n < 1 || 2 < n { switch n { default: return 0; case 1: return 1; case 2: return 2 } }`,
		"assigns":       `checked func F(n int) int ensures result == 1 || result == 2 { x := 1; switch n { case 1: x = 2; case 2: }; return x }`,
		"with init":     `checked func F(n int) int ensures result == 0 || n == 3 { switch m := n + 1; m { case 4: return m }; return 0 }`,
		"conditions":    `checked func F(n int) int ensures 0 <= result { switch { case n < 0: return 0; case n < 10, n == 20: return n }; return 1 }`,
		"strings":       `checked func F(s string) bool ensures result == (s == "a" || s == "b") { switch s { case "a", "b": return true }; return false }`,
		"trusted":       `checked func F(c Color) int ensures result == 1 || c != Red { switch c { case Red: return 1; case Blue: return 2 }; return 3 }`,
		"in a loop":     `checked func F(xs []int) int ensures result == 0 || result == 1 { n := 0; for _, x := range xs invariant n == 0 || n == 1 { switch x { case 1: n = 1; case 2: continue; case 3: for { break } }; }; return n }`,
		"nested":        `checked func F(a, b int) int ensures result <= 2 { switch a { case 1: switch b { case 1: return 1 }; default: return 2 }; return 0 }`,
		"own name":      `checked func F(x int) int ensures result == x { switch x { case 1: x := x; return x }; return x }`,
		"nothing":       `checked func F(x int) { switch x { } }`,

		"every up to i": `checked func F(xs []int) bool ensures !result || every(xs, func(i, x int) bool { return x == 1 }) { for i, x := range xs invariant every(xs, func(j, x int) bool { return j >= i || x == 1 }) { if x != 1 { return false } }; return true }`,
		"every shade":   `checked func F(cs []Color) int ensures result != 0 || every(cs, func(i int, c Color) bool { return shade(c) == 0 }) { for i, c := range cs invariant every(cs, func(j int, c Color) bool { return j >= i || shade(c) == 0 }) { switch s := shade(c); s { case 0: default: return 1 } }; return 0 }`,
	} {
		t.Run(name, func(t *testing.T) {
			if _, _, err := process("t.cube", []byte(switchGo+src)); err != nil {
				t.Error(err)
			}
		})
	}
	// A type and a method with the same name.
	if _, _, err := process("t.cube", []byte("package p\nimport \"smt\"\ntrusted type smt.Model\ntrusted type smt.Solver\ntrusted func (s smt.Solver) Model() smt.Model\n")); err != nil {
		t.Error(err)
	}
}

func TestSwitchReject(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		"forgets a value":    {`checked func F(n int) int ensures result != 0 { switch n { case 1: return 5; case 2: return 6 }; return 0 }`, "can't prove"},
		"unknown value":      {`checked func F(c Color) int ensures result != 0 { switch c { case Red: return 1; case Blue: return 2 }; return 0 }`, "can't prove"},
		"earlier case wins":  {`checked func F(n int) int ensures result == 2 || n != 1 { switch { case n < 5: return 1; case n == 1: return 2 }; return 0 }`, "can't prove"},
		"break":              {`checked func F(n int) int { for { switch n { case 1: break } } }`, "only leaves the switch"},
		"break in an if":     {`checked func F(n int) int { for { switch n { case 1: if n == 1 { break } } } }`, "only leaves the switch"},
		"fallthrough":        {`checked func F(n int) int { switch n { case 1: fallthrough; case 2: return 1 }; return 0 }`, "expected"},
		"call":               {`checked func G() int { return 1 }; checked func F(n int) int { switch G() { case 1: return 1 }; return 0 }`, "a name first"},
		"two defaults":       {`checked func F(n int) int { switch n { default: return 1; default: return 0 } }`, "a default already"},
		"other type":         {`checked func F(n int) int { switch n { case "a": return 1 }; return 0 }`, ""},
		"every but the last": {`checked func F(xs []int) bool ensures !result || every(xs, func(i, x int) bool { return x == 1 }) { for i, x := range xs invariant every(xs, func(j, x int) bool { return j >= i || x == 1 }) { if x != 1 { break } }; return true }`, "can't prove"},
		"one too many":       {`checked func F(xs []int) bool { for i, x := range xs invariant every(xs, func(j, x int) bool { return j > i || x == 1 }) { if x != 1 { return false } }; return true }`, "can't prove"},
	} {
		t.Run(name, func(t *testing.T) {
			_, _, err := process("t.cube", []byte(switchGo+c.src))
			if err == nil {
				t.Fatal("accepted")
			}
			if !strings.Contains(err.Error(), c.want) {
				t.Errorf("wrong error: %v", err)
			}
		})
	}
}

// Each if doubles the number of ways to get to the end. It has to give up in time.
func TestTooManyCases(t *testing.T) {
	src := "package p\npure type Box struct { N int }\nchecked func (b *Box) Set(n int) preserves owns(b) ensures b.N == n { b.N = n }\n" +
		"checked func F(b *Box, n int) preserves owns(b) { " + strings.Repeat("if b.N < n { b.Set(n) }; ", 30) + "}"
	if _, _, err := process("t.cube", []byte(src)); err == nil || !strings.Contains(err.Error(), "too many cases") {
		t.Errorf("wrong error: %v", err)
	}
}
