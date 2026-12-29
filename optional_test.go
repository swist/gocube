package main

import (
	"math/rand/v2"
	"strings"
	"testing"
)

const optionalGo = `package main
import ("fmt"; "sync"; "flag")
pure type Port struct { N int; Host *int } requires Host == nil || frozen(Host)
pure type Spec struct { Image int; Replicas *int; Sel *Port; Ports []Port } requires (Replicas == nil || frozen(Replicas)) && (Sel == nil || frozen(Sel))
pure type Site struct { Z int; Spec Spec }
pure type Lister struct { Size int; mu sync.Mutex; N int; Spec Spec } requires 0 <= N
checked func Val(p *int) int requires p == nil || reads(p) ensures p != nil || result == -1 { if p == nil { return -1 }; return *p }
checked func Show(p *int) int requires p == nil || frozen(p) ensures p == nil || result == *p { if p == nil { return 0 }; return *p }
checked func Fill(s *Site, n int) preserves owns(s) ensures s.Spec.Replicas != nil && s.Z == old(s.Z) { if s.Spec.Replicas == nil { s.Spec.Replicas = &n } }
checked func Give(s *Site) Spec requires reads(s) ensures result == s.Spec { return s.Spec }
checked func Read(l *Lister) int requires shared(l) ensures result == l.Size { l.mu.Lock(); n := l.Size; l.mu.Unlock(); return n }
var _ = fmt.Sprint
var _ = flag.Parse
`

// TestOptional is about pointers in a struct that nobody writes through.
func TestOptional(t *testing.T) {
	const take = `checked func F(s, d *Site) requires owns(s) && owns(d) `
	for name, src := range map[string]string{
		"the usual":            `checked func F(s *Site) int requires owns(s) { n := 1; if s.Spec.Replicas != nil { n = *s.Spec.Replicas }; m := n; s.Spec.Replicas = &m; return *s.Spec.Replicas }`,
		"copies share it":      take + `{ d.Spec.Replicas = s.Spec.Replicas; d.Spec = s.Spec; e := &Site{Spec: Spec{Replicas: s.Spec.Replicas}}; _ = e }`,
		"its value":            `checked func F(s *Site) int requires owns(s) ensures result == 3 { n := 3; s.Spec.Replicas = &n; return *s.Spec.Replicas }`,
		"in a slice":           `checked func F(s *Site) int requires reads(s) { k := 0; for _, p := range s.Spec.Ports { if p.Host != nil && *p.Host == 1 { k++ } }; return k }`,
		"one in another":       `checked func F(s *Site) int requires reads(s) { if s.Spec.Sel == nil || s.Spec.Sel.Host == nil { return 0 }; return *s.Spec.Sel.Host }`,
		"kept":                 `checked func F(s *Site) int requires owns(s) { p := s.Spec.Replicas; s.Spec.Replicas = nil; if p != nil { return *p }; return 0 }`,
		"to a goroutine":       `checked func F(s *Site) requires owns(s) { p := s.Spec.Replicas; if p != nil { go func() { fmt.Println(*p) }(); fmt.Println(*p) } }`,
		"read above the mutex": `checked func F(l *Lister) int requires shared(l) ensures result == l.Size { return l.Size }`,
		"all of a list":        `checked func F(xs []*Port) int requires reads(xs) && every(xs, func(i int, p *Port) bool { return p != nil && frozen(p) }) { n := 0; for _, p := range xs { if p.N > n { n = p.N } }; return n }`,
		"a flag":               `checked func F() { var a string; flag.StringVar(&a, "a", "x", ""); flag.Parse(); b := a; if a == "" { fmt.Println(b) } }`,
		"which one":            take + `{ if s.Spec.Replicas == d.Spec.Replicas { d.Z = 1 } }`,
	} {
		if err := goCheck(optionalGo + src); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
	// This only works if nobody copies a Spec, because the copy would have the same slice.
	alone := strings.Replace(optionalGo, "checked func Give", "func Give", 1)
	alone = strings.Replace(alone, "requires reads(s) ensures result == s.Spec { return", "{ return", 1)
	if err := goCheck(alone + `checked func F(s *Site) requires owns(s) { for i := range s.Spec.Ports { h := 1; p := &s.Spec.Ports[i]; if p.Host == nil { p.Host = &h } } }`); err != nil {
		t.Error(err)
	}
	for name, c := range map[string]struct{ src, want string }{
		"write through it":       {take + `{ if s.Spec.Replicas != nil { *s.Spec.Replicas = 3 } }`, "can't write through s.Spec.Replicas"},
		"write to it later":      {take + `{ n := 3; s.Spec.Replicas = &n; n = 4 }`, "can't write to n any more"},
		"write further in":       {take + `{ if s.Spec.Sel != nil { s.Spec.Sel.N = 3 } }`, "can't write through s.Spec.Sel"},
		"maybe nil":              {take + `{ d.Z = *s.Spec.Replicas }`, "isn't nil"},
		"only borrowed":          {`checked func F(s *Site, n *int) requires owns(s) && reads(n) { s.Spec.Replicas = n }`, "give it back"},
		"a goroutine has it":     {`checked func F(s *Site) requires owns(s) { n := 3; go func() { n = 4 }(); s.Spec.Replicas = &n }`, "possible race"},
		"written twice":          {`checked func F(s *Site) requires owns(s) { n := 3; p := &n; s.Spec.Replicas = p; *p = 4 }`, "can't write to"},
		"write above the mutex":  {`checked func F(l *Lister) requires shared(l) { l.Size = 1 }`, "l"},
		"it isn't steady":        {`checked func F(l *Lister) int requires shared(l) { return l.Size }; checked func G(l *Lister) requires shared(l) { l.mu.Lock(); l.Size = 1; l.mu.Unlock() }`, "l"},
		"below the mutex":        {`checked func F(l *Lister) int requires shared(l) { return l.N }`, "l.mu"},
		"write to one in a list": {`checked func F(xs []*Port) requires reads(xs) && every(xs, func(i int, p *Port) bool { return p != nil && frozen(p) }) { for _, p := range xs { p.N = 1 } }`, "can't write"},
		"one of a list is nil":   {`checked func F(xs []*Port) requires reads(xs) && every(xs, func(i int, p *Port) bool { return p == nil || frozen(p) }) { for _, p := range xs { fmt.Println(p.N) } }`, "nil"},
		"nil isn't frozen":       {`checked func G(p *Port) requires frozen(p) { }; checked func F() { G(nil) }`, "nil"},

		"flags change":       {`checked func F() { var a string; flag.StringVar(&a, "a", "x", ""); x := a; flag.Parse(); y := a; assert x == y }`, "can't prove this"},
		"flags in a closure": {`checked func F() { var a string; flag.StringVar(&a, "a", "x", ""); h := func() string { return a }; x := h(); flag.Parse(); y := h(); assert x == y }`, "can't prove this"},
		"write to a flag":    {`checked func F() { var a string; flag.StringVar(&a, "a", "x", ""); a = "y" }`, "Copy it to a new variable"},
		"a flag is passed":   {`checked func G(p *string) requires reads(p) { }; checked func F() { var a string; flag.StringVar(&a, "a", "x", ""); G(&a) }`, "Copy it to a new variable"},
		"read while parsing": {`checked func F() { var a string; flag.StringVar(&a, "a", "x", ""); var wg sync.WaitGroup; wg.Go(func() { fmt.Println(a) }); flag.Parse(); wg.Wait() }`, "possible race"},
		"volatile":           {`checked func F(p *string) requires volatile(p) { }`, "trusted func"},
		"give back a flag":   {`checked func F(p *string) preserves owns(p) { flag.StringVar(p, "a", "x", "") }`, "owns(p)"},
	} {
		if err := goCheck(optionalGo + c.src); err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: wrong error: %v", name, err)
		}
	}
}

// TestShared is about types that see to it themselves that anybody may use them.
func TestShared(t *testing.T) {
	const head = `package main
trusted type S shared
trusted func NewS() *S
	ensures result != nil
trusted func f(s *S)
	requires frozen(s)
pure type W struct { s *S } requires s == nil || frozen(s)
type S struct{}
func NewS() *S { return nil }
func f(s *S) {}
`
	for src, want := range map[string]string{
		`checked func F() { s := NewS(); w := W{s}; go f(s); f(w.s); w.s = nil }`: "",
		`checked func F() { s := NewS(); t := *s; _ = t }`:                        "half written",
		`checked func F() { s := NewS(); *s = *NewS() }`:                          "can't be replaced",
		`checked func F(s *S) requires owns(s) { }`:                               "nobody owns it",
	} {
		err := goCheck(head + src)
		if want == "" && err != nil || want != "" && (err == nil || !strings.Contains(err.Error(), want)) {
			t.Errorf("%s: %v", src, err)
		}
	}
}

// TestOptionalRandom copies such pointers around and changes what is next to them.
func TestOptionalRandom(t *testing.T) {
	mayHang(t)
	const start = "a := 1; b := 2; h := 7; s := &Site{Z: 1}; d := &Site{Spec: Spec{Image: 4, Replicas: &h, Ports: []Port{{N: 5}, {N: 6}}}}; var p Port; var q *int; l := &Lister{Size: 3, N: 1}; "
	look := []string{"a", "b", "s.Z", "d.Z", "s.Spec.Image", "Show(s.Spec.Replicas)", "Show(d.Spec.Replicas)", "len(s.Spec.Ports)", "len(d.Spec.Ports)", "Show(p.Host)", "p.N", "Show(q)", "Read(l)"}
	randomPrograms{header: optionalGo, start: start, used: "a, b, s, d, p, q, l", look: look, steps: 14, least: 0.3, stmt: func(r *rand.Rand, none string) string {
		pick := func(list ...string) string { return list[r.IntN(len(list))] }
		number := func() string {
			return pick("a", "b", "s.Z", "d.Z", "s.Spec.Image", "d.Spec.Image", "p.N", "l.Size")
		}
		ptr := func() string {
			return pick("s.Spec.Replicas", "d.Spec.Replicas", "p.Host", "q")
		}
		expr := func() string {
			e := pick("0", "1", "3", number(), number(), "Val("+ptr()+")", "Show("+ptr()+")")
			if r.IntN(3) == 0 {
				e += pick(" + ", " - ") + pick("1", "2", number())
			}
			return e
		}
		n := 0
		var stmt func(depth int) string
		stmt = func(depth int) string {
			n++
			x := "x" + strings.Repeat("y", n)
			switch r.IntN(20) {
			case 0, 1, 2:
				return pick("a", "b", "s.Z", "d.Z", "s.Spec.Image", "d.Spec.Image", "p.N") + " = " + expr()
			case 3, 4, 5:
				return x + " := " + expr() + "; " + ptr() + " = &" + x + pick("", "", "; "+x+"++", "; "+x+" = 9")
			case 6:
				return ptr() + " = " + pick(ptr(), "nil")
			case 7:
				return pick("s", "d") + ".Spec = " + pick("s.Spec", "d.Spec", "Give(s)", "Give(d)", "Spec{Image: "+expr()+"}")
			case 8:
				return pick("*s = *d", "*d = *s", "*s = Site{Spec: d.Spec}")
			case 9:
				return "Fill(" + pick("s", "d") + ", " + expr() + ")"
			case 10:
				return pick("s", "d") + ".Spec.Sel = &Port{N: " + expr() + ", Host: " + ptr() + "}"
			case 11:
				return "p = " + pick("Port{N: "+expr()+"}", "Port{Host: "+ptr()+"}", "d.Spec.Ports[0]", "d.Spec.Ports[1]")
			case 12:
				return "d.Spec.Ports[" + pick("0", "1") + "]" + pick(".N = "+expr(), ".Host = "+ptr(), " = p")
			case 13:
				return "s.Spec.Ports = append(s.Spec.Ports, p)"
			case 14:
				return "l.mu.Lock(); l.N = " + pick("l.Size", "2", "a") + "; " + pick("l.Spec = s.Spec; ", "") + "l.mu.Unlock()"
			case 15:
				return "l.mu.Lock(); " + pick("s.Spec = l.Spec; ", "a = l.N; ") + "l.mu.Unlock()"
			case 16:
				return "*" + ptr() + " = 5"
			}
			if depth == 0 {
				return pick("a++", "b--")
			}
			in := func() string { return stmt(depth-1) + "; " + stmt(depth-1) }
			cond := pick(ptr()+" != nil", ptr()+" == nil", expr()+" < "+expr(), ptr()+" == "+ptr())
			y := ptr()
			switch r.IntN(4) {
			case 0:
				return "if " + y + " != nil { " + pick("a", "s.Z", "d.Z") + " = *" + y + "; " + stmt(depth-1) + " }"
			case 1:
				return "for i := range 3 { a = i; " + in() + " }"
			}
			return "if " + cond + " { " + in() + " } else { " + stmt(depth-1) + " }"
		}
		return stmt(2)
	}}.run(t, 25)
}
