package main

import (
	"strings"
	"testing"
)

const globalsGo = `package p
import ("fmt"; "sync"; "time")
pure type C struct { mu sync.Mutex; n int }
pure type L struct { X []int }
checked var n int
checked var xs = []int{1, 2}
checked var c C
pure var K = []int{4}
`

// TestGlobals has variables of the package that change.
func TestGlobals(t *testing.T) {
	err := goCheck(`package main
import ("fmt"; "sync")
pure type V struct { X, Y int }
pure type C struct { mu sync.Mutex; n int }
checked var m map[string]V
checked var visits int
checked var last = V{1, 2}
checked var ( xs []int; seen = map[int]bool{} )
checked var c C
checked func count() preserves owns(&visits) ensures visits == old(visits) + 1 { visits++ }
checked func both() preserves owns(&visits) && owns(&last) requires visits > 0 { last.X = visits; visits, last.Y = 0, 1 }
checked func add(k string) preserves owns(&m) requires m != nil ensures m != nil { m[k] = V{}; delete(m, "x") }
checked func hit() { c.mu.Lock(); defer c.mu.Unlock(); c.n++ }
checked func get() (int, error) { return 1, nil }
checked func main() {
	assert visits == 0 && last.X == 1
	m = make(map[string]V)
	m["Bell Labs"] = V{1, 2}
	add("x")
	count()
	assert visits == 1
	both()
	hit()
	go hit()
	xs = append(xs, 1, 2)
	xs[0] = 3
	seen[1] = true
	var err error
	visits, err = get()
	for i, x := range xs { fmt.Println(i, x) }
	fmt.Println(m["Bell Labs"], visits, xs, err, seen[1])
}
`)
	if err != nil {
		t.Error(err)
	}
}

func TestGlobalsReject(t *testing.T) {
	for _, c := range [][2]string{
		{`checked func F() { n = 1 }`, `can't prove that &n may be written to here`},
		{`checked func F() int { return n }`, `can't prove that &n may be read here`},
		{`pure func F() int { return n }`, `only a checked func can look through a pointer. What is ther`},
		{`checked func main() { n = 1; assert n == 2 }`, `can't prove this`},
		{`checked func main() { n = 1; go func() { n = 2 }(); n = 3 }`, `possible race: can't prove that &n may be written to here`},
		{`checked func G() preserves owns(&n) { n++ }; checked func main() { G(); assert n == 0 }`, `can't prove this`},
		{`checked func G() preserves owns(&n) { n++ }; checked func main() { go G(); n = 1 }`, `possible race: can't prove that &n may be written to here`},
		{`checked func G() { main() }; checked func main() { n = 1 }`, `main has the variables of the package when the program start`},
		{`checked func main() requires false { }`, `nobody calls main, so nobody can prove what it requires`},
		{`checked func init() requires owns(&n) { }`, `nobody calls init, so nobody can prove what it requires`},
		{`checked func init() { n = 2 }`, `can't prove that &n may be written to here`},
		{`checked func main() { c.n = 1 }`, `possible race: can't prove that &c may be written to here`},
		{`checked func main() { ys := xs; xs[0] = 3; assert ys[0] == 1 }`, `something here writes to a slice or a map through a pointer`},
		{`checked func main() { xs[2] = 3 }`, `can't prove that this index is below the length`},
		{`checked func main() { xs = K; xs[0] = 1 }`, `something here writes to a slice or a map through a pointer`},
		{`checked var ys = K; checked func main() { ys[0] = 1 }`, `funcs may write to ys, so it needs a value of its own: make(`},
		{`checked func main() { keep(func() { n = 1 }) }; trusted func keep(f func())`, `can't prove that &n may be written to here`},
		{`checked func main() { c.mu.Lock(); c.mu.Lock() }`, `deadlock: &c.mu is already locked here, since it was locked`},
	} {
		err := goCheck(globalsGo + c[0])
		if err == nil || unused(err) {
			t.Errorf("accepted: %s", c[0])
		} else if !strings.Contains(err.Error(), c[1]) {
			t.Errorf("wrong error: %s\n%v", c[0], err)
		}
	}
}
