package main

import (
	"fmt"
	"io/fs"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

const basicsGo = `package p
import ("fmt"; "math"; "time"; "errors"; "strings")
const Big = 1 << 100
const (
	KB = 1 << (10 * (iota + 1))
	MB
)
pure type Weekday int
const (Sunday Weekday = iota; Monday; Tuesday)
pure type Celsius float64
pure type Point struct { X, Y int }
pure var Primes = []int{2, 3, 5}
pure var Origin, One = Point{}, Point{X: 1, Y: 1}
pure var ErrNo = errors.New("no")
pure var Start = &Point{X: 3}
pure var ready bool
trusted func step() int
checked func (d Weekday) Next() Weekday ensures result == (d + 1) % 7 { return (d + 1) % 7 }
checked func Two() (int, int) ensures result == 1 && result2 == 2 { return 1, 2 }
pure func Total(xs ...int) int { return len(xs) }
func step() int { return 0 }
var _, _, _, _, _ = fmt.Sprint, math.Abs, time.Now, errors.New, strings.Index
`

func TestBasics(t *testing.T) {
	for name, src := range map[string]string{
		"constants":         `checked func F() { assert Big >> 99 == 2; assert KB == 1024 && MB == 1048576; const x = Big * 4 / Big; assert x == 4; assert 'a' + 1 == 98; assert 7 / 2 == 3 && 7 / 2.0 == 3.5 }`,
		"typed constants":   `checked func F() Weekday ensures result == 2 { return Monday.Next() }`,
		"local group":       `checked func F() { const (a = iota * 10; b; c); assert a == 0 && b == 10 && c == 20 }`,
		"hide a constant":   `checked func F(KB int) int ensures result == KB { return KB }`,
		"float constants":   `checked func F() { x := 1.5; assert x * 2 == 3; y := x + 1; assert y == 2.5; var z float32 = 0.1; assert float64(z) != 0.1; assert !(x < 1) }`,
		"float order":       `checked func F(a, b, c float64) requires a < b && b <= c { assert a < c; assert !(c <= a); assert a != c }`,
		"not NaN":           `checked func F(a float64) requires a > 0 { assert a >= 0; if a == a { return }; assert false }`,
		"same value":        `pure func Half(x float64) float64 { return x / 2 }; checked func F(a float64) float64 ensures result == Half(a) { return a / 2 }`,
		"minus":             `checked func F(a int) int ensures result == 0 - a { return -a }`,
		"a rune":            `checked func F(c rune) bool ensures !result || c >= 97 { return 'a' <= c && c <= 'z' }`,
		"bits":              `checked func F(x int) requires 0 <= x { assert x & 7 <= 7; assert x >> 1 <= x; assert x << 3 == x * 8; assert x &^ 1 <= x; assert x | 1 >= x; y := ^x; assert y == -1 - x }`,
		"index by bits":     `checked func F(xs []int, h uint32) int requires len(xs) == 16 { return xs[h & 15] }`,
		"shift a variable":  `checked func F(n uint) int { return 1 << n }`,
		"shift takes type":  `checked func F(n uint) uint8 { var x uint8 = 1 << n; return x | 1 << n }`,
		"int64":             `checked func F(n int64) int ensures int64(result) == n { return int(n) }`,
		"big int64":         `checked func F() { x := int64(1) << 40; assert x > 1000000000000; assert x / 1024 == 1 << 30 }`,
		"nanoseconds":       `checked func F(n int64) requires 0 <= n && n < 60 { d := time.Duration(n) * time.Second; assert d <= time.Minute }`,
		"several variables": `checked func F() { var a, b int; var c, d = 1, 2; var (e string; f = 2.5); var g, h int = Two(); assert a + b + c + d + g + h == 6 && e == "" && f == 2.5 }`,
		"typed variable":    `checked func F() { var x float64 = 3; var e error = nil; assert x == 3 && e == nil }`,
		"swap elements":     `checked func F(xs []int, i, j int) requires 0 <= i && i < len(xs) && 0 <= j && j < len(xs) preserves owns(xs) ensures xs[i] == old(xs[j]) && xs[j] == old(xs[i]) { xs[i], xs[j] = xs[j], xs[i] }`,
		"swap fields":       `checked func F(p *Point) preserves owns(p) ensures p.X == old(p.Y) && p.Y == old(p.X) { p.X, p.Y = p.Y, p.X }`,
		"call to fields":    `checked func F(p *Point) preserves owns(p) ensures p.X == 1 && p.Y == 2 { p.X, p.Y = Two() }`,
		"to nothing":        `checked func F(p *Point) preserves owns(p) ensures p.X == 2 { _, p.X = Two(); _ = p.Y; _, _ = Two() }`,
		"break in a switch": `checked func F(n int) int ensures result <= 2 { x := 1; switch { case n > 0: if n > 5 { break }; x = 2 }; return x }`,
		"break out of both": `checked func F(xs []int) int ensures result == -1 || 0 <= result { r := -1; find: for i, x := range xs invariant r == -1 { switch { case x == 3: r = i; break find; case x < 0: continue find } }; return r }`,
		"falls through":     `checked func F(n int) int ensures n != 1 || result == 3 { x := 0; switch n { case 1: x++; fallthrough; case 2: x += 2; default: x = 9 }; return x }`,
		"tag of any kind":   `checked func F(n int) int ensures result != 2 { switch step() + n { case 1: return 1 }; switch true { case n > 3: return 3 }; return 0 }`,
		"labels":            `checked func F(n int) int { c := 0; outer: for i := 0; i < n; i++ { for j := 0; j < n; j++ { if j == 3 { continue outer }; if i == 5 { break outer }; if c < 100 { c++ } } }; return c }`,
		"range with =":      `checked func F(xs []int) int { i := 7; for i = range xs { }; return i }`,
		"float loop":        `checked func F(x float64) { for x < 100 { y := x + 1; if !(x < y) { return }; x = y } }`,
		"strings":           `checked func F(s string) { assert "abc"[1] == 'b'; assert len(s + "xy") == len(s) + 2; if len(s) > 3 { t := s[1:3]; assert len(t) == 2 && t[0] == s[1] }; assert "ab"[:1] == "a" }`,
		"range a string":    `checked func F(s string) int { n := 0; for i, r := range s invariant 0 <= n { assert i < len(s); if r == 'x' && n < 100 { n++ } }; return n }`,
		"bytes":             `checked func F(s string) { b := []byte(s); assert len(b) == len(s); b = append(b, 'x'); t := string(b); assert len(t) == len(s) + 1; r := []rune("abc"); u := string(r) }`,
		"part of a slice":   `checked func F(xs []int) []int requires len(xs) == 4 ensures len(result) == 2 && result[0] == xs[1] { return xs[1:3] }`,
		"defer anything":    `checked func F() { defer fmt.Println("done"); for i := 0; i < 10; i++ { defer fmt.Println(i) } }`,
		"defer changes it":  `checked func F(n int) (r int, err error) ensures r == n + 1 && err == ErrNo { defer func() { r++; if err == nil { err = ErrNo } }(); return n, nil }`,
		"defer in order":    `checked func F(p *Point) preserves owns(p) ensures p.X == 2 { defer func() { p.X = 2 }(); defer func() { p.X = 1 }() }`,
		"defer changes one": `checked func F(n int) (_, r int) ensures r == 6 { defer func() { r++ }(); return n, 5 }`,
		"defer sees later":  `checked func F() (r int) ensures r == 5 { x := 1; defer func() { r = x }(); { x := 3; _ = x }; x = 5; return 0 }`,
		"defer a method":    `checked func (p *Point) Reset() preserves owns(p) ensures p.X == 0 { p.X = 0 }; checked func F(p *Point) preserves owns(p) ensures p.X == 0 { defer p.Reset(); p.X = 4 }`,
		"package variables": `checked func F() int ensures result == 5 { assert len(Primes) == 3 && Origin.X == 0 && One == (Point{1, 1}); assert ErrNo != nil && ErrNo.Error() == "no" && !ready; return Primes[2] }`,
		"a fixed pointer":   `checked func F() int ensures result == 3 { fmt.Println(Start); return Start.X }`,
		"the library":       `checked func F(s string) { assert math.Pi > 3.14 && math.Pi < 3.15; assert math.MaxInt32 == 2147483647; if strings.HasPrefix(s, "ab") { t := s[2:] }; h := time.Now().Hour(); assert h < 24 }`,
		"any number of":     `checked func F(xs []int) { assert Total() == 0 && Total(1, 2) == 2; assert Total(xs...) == len(xs); G(1, 2.5, 3) }; checked func G(n int, fs ...float64) requires len(fs) == 2 { }`,
		"empty statement":   `checked func F() { { x := 1; _ = x }; { x := "a"; _ = x } }`,
	} {
		t.Run(name, func(t *testing.T) {
			if err := goCheck(basicsGo + src); err != nil && !unused(err) {
				t.Error(err)
			}
		})
	}
}

func TestBasicsReject(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		"too big":              {`checked func F() int { return Big }`, "doesn't fit in int"},
		"too big for a byte":   {`checked func F() uint8 { return 256 }`, "doesn't fit in uint8"},
		"half an int":          {`checked func F() int { return 1.5 }`, "isn't a whole number"},
		"cut off":              {`checked func F() int { return int(2.5) }`, "doesn't round constants"},
		"wrong constant":       {`checked func F() { assert KB == 1000 }`, "can't prove"},
		"assign to a constant": {`checked func F() { KB = 3 }`, "undefined"},
		"defined by itself":    {`const A = B; const B = A; checked func F() { assert A == 1 }`, "defined with itself"},
		"zero constant":        {`checked func F(n int) int { return n / (KB - 1024) }`, "divisor is 0"},
		"typed constant":       {`checked func F(n int) bool { return n < int32(3) }`, "type mismatch"},
		"zero float":           {`checked func F() float64 { return 1.0 / 0 }`, "divide a constant by 0"},
		"away from the limit":  {`checked func F(x float64) { for x < 100 { x -= 0.5 } }`, "ends"},
		"too little to matter": {`checked func F(x float64) { for x < 1e300 { x += 0.5 } }`, "ends"},
		"NaN isn't itself":     {`checked func F(a float64) { if a != a { assert false } }`, "can't prove"},
		"not less, not more":   {`checked func F(a, b float64) { if !(a < b) { assert a >= b } }`, "can't prove"},
		"add and take away":    {`checked func F(a, b float64) { x := a + b; assert x - b == a }`, "can't prove"},
		"minus zero":           {`checked func F(a float64) { if a == 0 { assert 1 / a == 1 / 0.5 * 0 } }`, ""},
		"zeros differ":         {`pure func Same(a, b float64) bool { return a == b }; checked func F(a, b float64) ensures !Same(a, b) || a == b { }`, "can't prove"},
		"fused":                {`checked func F(a, b, c float64) { x := a * b + c; y := a * b + c; assert x == y }`, "can't prove"},
		"fused in a pure func": {`pure func F(a, b, c float64) float64 { return a * b + c }`, "rounding of the product"},
		"any float to int":     {`checked func F(x float64) int ensures 0 <= result requires x > 0 { return int(x) }`, "can't prove"},
		"float to int, pure":   {`pure func F(x float64) int { return int(x) }`, "different one on each machine"},
		"mixed":                {`checked func F(x float64, n int) float64 { return x + n }`, "type mismatch"},
		"shift back":           {`checked func F(x int, n int) int { return x << n }`, "isn't negative"},
		"shift out":            {`checked func F(x int) { assert x << 3 >> 3 == x }`, "can't prove"},
		"bit too many":         {`checked func F(xs []int, h uint32) int requires len(xs) == 16 { return xs[h & 16] }`, "below the length"},
		"int64 in an int32":    {`checked func F(n int64) { assert int64(int32(n)) == n }`, "can't prove"},
		"same place":           {`checked func F(xs []int) requires len(xs) == 2 && xs[0] == 0 preserves owns(xs) { i := 0; i, xs[i] = 1, 5; assert xs[0] == 5 }`, "Give each its own line"},
		"one after the other":  {`checked func F(p *Point) preserves owns(p) ensures p.X == p.Y { p.X, p.Y = p.Y, p.X }`, "can't prove"},
		"break the wrong one":  {`checked func F(xs []int) int ensures result == 0 { r := 0; for _, x := range xs { switch x { case 1: r = 1; break } }; return r }`, "can't prove"},
		"no such label":        {`checked func F(xs []int) { for range xs { break out } }`, "called out"},
		"past the string":      {`checked func F(s string) uint8 { return s[0] }`, "below the length"},
		"range skips bytes":    {`checked func F(s string) int ensures result == len(s) { n := 0; for range s { n++ }; return n }`, "can't prove"},
		"part past the end":    {`checked func F(xs []int) []int { return xs[:1] }`, "ends inside"},
		"part backwards":       {`checked func F(xs []int) []int requires len(xs) == 4 { return xs[3:2] }`, "end before it begins"},
		"write to a part":      {`checked func F() { xs := make([]int, 4); ys := xs[1:]; xs[1] = 3; assert ys[0] == 0 }`, "can't prove this"},
		"defer the last one":   {`checked func F(p *Point) preserves owns(p) ensures p.X == 1 { defer func() { p.X = 2 }(); defer func() { p.X = 1 }() }`, "can't prove"},
		"defer in a loop":      {`checked func F(p *Point) preserves owns(p) { for i := 0; i < 3; i++ { defer func() { p.X = i }() } }`, "can't be used in a loop"},
		"defer what changes":   {`checked func F() { xs := make([]int, 1); defer fmt.Println(xs); xs[0] = 1 }`, "could change before"},
		"change a pure var":    {`checked func F() { Primes[0] = 1 }`, "undefined variable"},
		"change it elsewhere":  {`func F() { Primes[0] = 1 }`, "nothing may change it"},
		"change what it is at": {`checked func F() { Start.X = 1 }`, "may only read"},
		"point to a pure var":  {`func F() *Point { return &Origin }`, "nothing may change it"},
		"wrong about one":      {`checked func F() { assert Primes[0] == 3 }`, "can't prove"},
		"wrong trusted const":  {`trusted const time.Second = 5; checked func F() { }`, "duplicate"},
		"no library func":      {`checked func F() { fmt.Sscanln("3") }`, "undefined"},
	} {
		t.Run(name, func(t *testing.T) {
			err := goCheck(basicsGo + c.src)
			if err == nil || unused(err) {
				t.Fatal("accepted")
			}
			if !strings.Contains(err.Error(), c.want) {
				t.Errorf("wrong error: %v", err)
			}
		})
	}
}

// TestLibrary has the Go compiler compare what std says with Go's own library.
func TestLibrary(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module lib\ngo 1.24\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	err := fs.WalkDir(library, "std", func(path string, d fs.DirEntry, err error) error {
		first, _, _ := strings.Cut(strings.TrimPrefix(path, "std/"), "/")
		if err != nil || d.IsDir() || strings.Contains(first, ".") { // it would have to be downloaded, see TestControllers
			return err
		}
		src, err := library.ReadFile(path)
		if err != nil {
			return err
		}
		_, out, err := process(path, src)
		if err != nil {
			t.Error(err)
			return nil
		}
		at := filepath.Join(dir, strings.TrimSuffix(path, ".cube"))
		if err := os.MkdirAll(at, 0o755); err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(at, "lib.go"), out, 0o644)
	})
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "build", "./...")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Errorf("%v\n%s", err, out)
	}
}

const basicsRandomGo = `package main
import "fmt"
pure type Point struct { X, Y int }
const Four = 1 << (iota + 2)
checked func yes(b bool) int ensures b && result == 1 || !b && result == 0 { if b { return 1 }; return 0 }
checked func Late(n int) (r int) ensures r == n + 2 { defer func() { r += 2 }(); return n }
`

// TestBasicsRandom writes programs with bits, floats, strings, labels and assignments to
// several places.
func TestBasicsRandom(t *testing.T) {
	const start = `a := 1; b := 2; w := uint8(200); i := int32(-5); h := uint64(9); l := int64(3); f := 1.5; g := float32(0.1); s := "ab"; xs := []int{4, 5, 6}; p := &Point{X: 1, Y: 2}; `
	look := []string{"a", "b", "int(w)", "int(i)", "int(l)", "int(h & 1023)", "yes(f < 2)", "yes(f == 1.5)", "yes(g <= 0.1)", "yes(f != f)", "len(s)", `yes(s == "ab")`, "xs[0]", "xs[1]", "p.X", "p.Y"}
	randomPrograms{basicsRandomGo, start, "a, b, w, i, h, l, f, g, s, xs, p, fmt.Sprint()", look, func(r *rand.Rand, none string) string {
		pick := func(list ...string) string { return list[r.IntN(len(list))] }
		var num func(x string) string // of the type of x
		num = func(x string) string {
			to := map[string]string{"a": "int", "w": "uint8", "i": "int32", "h": "uint64", "l": "int64"}[x]
			switch r.IntN(9) {
			case 0, 1:
				return pick("1", "2", "3", "7", "100", "Four", "0", "'a'")
			case 2, 3:
				return x
			case 4:
				return to + "(" + pick("a", "b", "w", "i", "l", "h", "xs[1]", "p.Y") + ")"
			case 5:
				return "(" + num(x) + pick(" << ", " >> ") + pick("1", "3", "w % 9", "9", "40") + ")"
			case 6:
				return pick("-", "^") + to + "(" + num(x) + ")"
			}
			return "(" + to + "(" + num(x) + ")" + pick(" & ", " | ", " ^ ", " &^ ", " + ", " - ", " * ", " / ", " % ") + to + "(" + num(x) + "))"
		}
		var float func() string
		float = func() string {
			switch r.IntN(6) {
			case 0, 1:
				return pick("0.5", "2", "1e3", "-1.25", "0", "0.1")
			case 2:
				return "f"
			case 3:
				return pick("float64(g)", "float64(a)", "float64(l)", "float64(w)")
			}
			return "(float64(" + float() + ")" + pick(" + ", " - ", " * ", " / ") + float() + ")"
		}
		cond := func() string {
			switch r.IntN(4) {
			case 0:
				return float() + pick(" < ", " <= ", " > ", " == ", " != ") + "float64(" + float() + ")"
			case 1:
				return "s" + pick(" == ", " != ") + pick(`"ab"`, `"b"`, `"xab"`, "s[:1]")
			}
			x := pick("a", "w", "i", "h", "l")
			return x + pick(" < ", " <= ", " > ", " == ", " != ") + num(x)
		}
		place := func() string { return pick("a", "b", "xs[0]", "xs[1]", "xs[2]", "p.X", "p.Y") }
		var stmt func(depth int) string
		stmt = func(depth int) string {
			switch r.IntN(20) {
			case 0, 1, 2:
				x := pick("a", "w", "i", "h", "l")
				return x + " = " + num(x)
			case 3:
				x := pick("a", "w", "i", "h", "l")
				return x + pick(" &= ", " |= ", " ^= ", " &^= ", " <<= ", " >>= ", " += ") + pick("1", "3", "5")
			case 4, 5:
				x, y := place(), place()
				if x == y {
					return x + " = " + num("a")
				}
				return x + ", " + y + " = " + pick(y+", "+x, num("a")+", "+x, y+", "+num("a"), y+" + 1, "+x+" - 1")
			case 6, 7:
				return "f = " + float()
			case 8:
				return "g = " + pick("float32(f)", "g / 3", "g * 2", "0.1", "float32(a)")
			case 9, 10:
				return "s = " + pick(`"ab"`, `"b"`, `s + "x"`, `"x" + s`, "s[1:]", "s[:1]", "string([]byte(s))", "s + s")
			case 11:
				return "a = len(s); if a > 1 { b = int(s[1]) }"
			case 12:
				return place() + " = Late(" + num("a") + ")"
			case 13:
				return place() + " = int(" + pick("w", "i", "l") + ")"
			}
			if depth == 0 {
				return "b++"
			}
			one, two := stmt(depth-1), stmt(depth-1)
			switch r.IntN(4) {
			case 0:
				out := fmt.Sprintf("out%d", r.Uint32())
				return out + ": for k := range 3 { for range 2 { if k == 1 && " + cond() + " { " + pick("continue ", "break ") + out + " }; if " + cond() + " { " + pick("break", "continue") + " }; " + one + " } }"
			case 1:
				return "switch x := " + num("a") + "; x & 3 { case 0: " + one + pick("; fallthrough", "; if "+cond()+" { break }; a = 9", "") + "; case 1, 2: " + two + "; default: b-- }"
			}
			return "if " + cond() + pick(" && ", " || ") + cond() + " { " + one + " } else { " + two + " }"
		}
		return stmt(2)
	}, 7, 0}.run(t, 12)
}

// TestRangeOverNew has a loop over new objects, which the checker takes one by one.
func TestRangeOverNew(t *testing.T) {
	const text = "package main\npure type A struct{ N int }\nchecked func F() int ensures result == SUM {\n\ts := 0\n\tfor i, a := range []*A{&A{N: 1}, &A{N: 2}, &A{N: 3}} {\n\t\tif a.N == 2 { continue }\n\t\tfor j := 0; j < 3; j++ { if j == 1 { continue }; if j == 2 { break } }\n\t\tswitch { case a.N == 5: break; default: s += i }\n\t\tif a.N == 3 { break }\n\t\ts += a.N\n\t}\n\treturn s\n}\n"
	for sum, ok := range map[string]bool{"3": true, "4": false} { // 0 + 1 + 2
		if err := goCheck(strings.Replace(text, "SUM", sum, 1)); (err == nil) != ok {
			t.Errorf("%s: %v", sum, err)
		}
	}
}
