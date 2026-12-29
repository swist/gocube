package main

import (
	"math/rand/v2"
	"testing"
)

const ifacesGo = `package main
import ("errors"; "fmt")
pure type Base struct { ID, Z int }
checked func (b *Base) Up(n int) preserves owns(b) ensures b.ID == old(b.ID) + n && b.Z == old(b.Z) { b.ID += n }
checked func (b Base) Twice() int ensures result == b.ID * 2 { return b.ID * 2 }
pure type User struct { Base; Age int }
pure type Sizer interface { pure Size() int ensures 0 <= result }
pure type Upper interface {
	Up(n int) preserves owns(self)
}
pure type Twicer interface { Twice() int }
pure type Num int
pure func (n Num) Size() int ensures 0 <= result { if n < 0 { return 0 }; return int(n) }
checked func (n Num) Up(k int) { }
pure type Pair struct { X, Y int }
pure func (p Pair) Size() int ensures result == 3 { return 3 }
checked func (p Pair) Error() string { return "pair" }
pure type Fail struct { Code int }
checked func (f *Fail) Error() string requires reads(f) { if f.Code == 1 { return "one" }; return "fail" }
checked func Lift(u Upper) preserves owns(u) requires u != nil { u.Up(1) }
checked func Set(v any, n int) preserves owns(v) { switch p := v.(type) { case *Base: p.ID = n; case *User: p.Age = n; p.Up(1); case *int: *p = n } }
checked func Kind(v any) int ensures v != nil || result == 0 {
	switch x := v.(type) { case nil: return 0; case int: return x; case Num, bool: return 1; case Pair: return x.X; case *Base: return x.ID; case error: return 5; case Sizer: return x.Size() }
	return 9
}
checked func Try(n int) error ensures n != 0 || err == nil { if n == 0 { return nil }; if n == 1 { return &Fail{n} }; return Pair{n, n} }
checked func Code(err error) int { var f *Fail; if errors.As(err, &f) { return f.Code }; if p, ok := err.(Pair); ok { return p.X }; if err == nil { return -1 }; return -2 }
checked func Same[T comparable](a, b T) int ensures (result == 1) == (a == b) { if a == b { return 1 }; return 0 }
`

// TestInterfacesRandom puts all kinds of values in interfaces, and takes them out again.
func TestInterfacesRandom(t *testing.T) {
	mayHang(t)
	const start = "a := 1; b := 2; v := Base{1, 2}; w := User{Base{3, 4}, 5}; p := &Base{6, 7}; q := &User{Base{8, 9}, 1}; var x any = 1; var y any = Pair{1, 2}; var s Sizer = Num(3); var e error; ok := true; "
	look := []string{"a", "b", "v.ID", "v.Z", "w.ID", "w.Age", "w.Base.Z", "p.ID", "p.Z", "q.ID", "q.Age", "s.Size()"}
	randomPrograms{header: ifacesGo, start: start, used: "a, b, v, w, p, q, x, y, s, e, ok", look: look, steps: 11, least: 0.3, stmt: func(r *rand.Rand, none string) string {
		pick := func(list ...string) string { return list[r.IntN(len(list))] }
		place := func() string {
			return pick("a", "b", "v.ID", "v.Z", "w.ID", "w.Age", "w.Base.ID", "p.ID", "p.Z", "q.ID", "q.Age", "q.Base.Z")
		}
		expr := func() string {
			e := pick("0", "1", "3", place(), place(), "s.Size()")
			if r.IntN(3) == 0 {
				e += pick(" + ", " - ") + pick("1", "2", place())
			}
			return e
		}
		value := func() string {
			return pick(expr(), "Num("+expr()+")", "Pair{"+expr()+", 1}", "v", "w", "&Base{1, 2}", "&User{}", "p", "q", "&Fail{"+pick("1", "2")+"}", "true", `"s"`, "nil", "x", "y", "s", "e")
		}
		typ := func() string {
			return pick("int", "Num", "Pair", "Base", "User", "*Base", "*User", "*Fail", "bool", "error", "Sizer", "Twicer")
		}
		var stmt func(depth int) string
		stmt = func(depth int) string {
			switch r.IntN(26) {
			case 0, 1, 2:
				return place() + " = " + expr()
			case 3, 4, 5:
				return pick("x", "y") + " = " + value()
			case 6:
				return "s = " + pick("Num("+expr()+")", "Pair{}", "Pair{a, b}")
			case 7:
				return "e = " + pick("Try("+expr()+")", "nil", "&Fail{a}", "Pair{b, 1}")
			case 8, 9:
				return pick("v", "w", "p", "q", "w.Base") + ".Up(" + expr() + ")"
			case 10:
				return pick("a", "b") + " = " + pick("v", "w", "p", "q") + ".Twice()"
			case 11, 12:
				return pick("Lift", "Lift", "Set") + "(" + pick("p", "q", "&v", "&w", "Num(1)") + pick("", ", "+expr()) + ")"
			case 13:
				return "Set(" + pick("p", "q", "&v", "&w", "&a", "&w.Base", "&q.Age", "3", "v") + ", " + expr() + ")"
			case 14:
				return pick("a", "b") + " = Kind(" + value() + ")"
			case 15:
				return pick("a", "b") + " = Code(" + pick("e", "Try("+expr()+")") + ")"
			case 16:
				return pick("a", "b") + " = Same(" + pick("a, b", "v, w.Base", "p, &v", "p, p", "w, *q", "Pair{a, 1}, Pair{1, a}", `"a", "a"`) + ")"
			}
			if depth == 0 {
				return pick("a++", "b--")
			}
			in := func() string { return stmt(depth-1) + "; " + stmt(depth-1) }
			from := pick("x", "y", "x", "y", "e", "s")
			switch r.IntN(8) {
			case 0:
				return "for i := 0; i < 2; i++ { " + in() + " }"
			case 1, 2:
				return "if t, ok := " + from + ".(" + typ() + "); ok { _ = t; " + in() + " } else { _ = t; " + stmt(depth-1) + " }"
			case 3:
				ty, use := pick("int", "Num"), "a = int(t)"
				if r.IntN(2) == 0 {
					ty, use = pick("*Base", "Base", "*User", "User"), "a = t.ID"
				}
				return "if t, ok := " + from + ".(" + ty + "); ok { " + use + "; " + stmt(depth-1) + " }"
			case 4:
				return "switch t := " + from + ".(type) { case int: b = t; case *Base: a = t.ID; " + stmt(depth-1) + "; case Pair: b = t.X; case nil: " + stmt(depth-1) + "; case error, bool: b = 4; default: _ = t; " + stmt(depth-1) + " }"
			case 5:
				return "if " + pick("x == y", "x != nil", "e == nil", "x == any(a)", "e != nil", "ok") + " { " + in() + " }"
			case 6:
				return "f := " + pick("v", "w", "p", "q") + pick(".Up", ".Up") + "; f(" + expr() + "); " + stmt(0) + "; f(1)"
			}
			return "if " + expr() + " < " + expr() + " { " + in() + " } else { " + stmt(depth-1) + " }"
		}
		return stmt(2)
	}}.run(t, 24)
}
