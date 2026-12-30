package main

import (
	"os/exec"
	"strings"
	"testing"
)

const ghostsGo = `package p
import "errors"
pure type State struct { N int; Name string }
proof var state State
pure type A struct { X int }
pure type B struct { Y int }
pure type Thing interface { Kind() string requires reads(self) }
checked func (a *A) Kind() string requires reads(a) { return "a" }
checked func (b *B) Kind() string requires reads(b) { return "b" }
pure type Server interface {
	Send(t Thing) error
		requires t != nil
		preserves owns(t) && owns(&state)
		requires whenIs(t, func(a *A) bool { return a.X > 0 })
		ensures whenIs(t, func(a *A) bool { return a.X == old(a.X) && state.N == old(a.X) })
		ensures whenIs(t, func(b *B) bool { return state == old(state) })
}
var _ = errors.New
`

func TestGhosts(t *testing.T) {
	for name, src := range map[string]string{
		"learns":       `checked func F(s Server) requires s != nil preserves owns(&state) ensures state.N == 3 { a := &A{3}; s.Send(a); assert a.X == 3 }`,
		"another type": `checked func F(s Server) requires s != nil preserves owns(&state) ensures state == old(state) { b := &B{0}; s.Send(b) }`,
		"through an interface": `pure type Job interface { Run(n int) }
pure type R struct { s Server } requires s != nil
checked func (r *R) Run(n int) requires reads(r) preserves owns(&state) ensures n <= 0 || state.N == n { if n > 0 { a := &A{n}; r.s.Send(a) } }
checked func F(s Server) (j Job) requires s != nil { return &R{s} }`,
		"main has it": `checked func main() { assert state == state }`,
		"in a loop":   `checked func F(s Server, n int) requires s != nil && n > 0 preserves owns(&state) ensures state.N == n { for i := 0; i < 3; i++ invariant i == 0 || state.N == n { a := &A{n}; s.Send(a) } }`,
	} {
		if err := goCheck(ghostsGo + src); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestGhostsReject(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		"in code":           {`checked func F() int preserves owns(&state) { return state.N }`, "isn't there when the program runs"},
		"changed":           {`checked func F() preserves owns(&state) { state.N = 1 }`, "isn't there when the program runs"},
		"not asked for":     {`checked func F(s Server) requires s != nil { a := &A{3}; s.Send(a) }`, "owns(&state)"},
		"when it isn't":     {`checked func F(s Server) requires s != nil preserves owns(&state) { a := &A{0}; s.Send(a) }`, "what Server.Send requires"},
		"wrong claim":       {`checked func F(s Server) requires s != nil preserves owns(&state) ensures state.N == 4 { a := &A{3}; s.Send(a) }`, "what is ensured"},
		"other type's rule": {`checked func F(s Server) requires s != nil preserves owns(&state) ensures state.N == 3 { b := &B{3}; s.Send(b) }`, "what is ensured"},
		"unknown type":      {`checked func F(s Server, x Thing) requires s != nil && x != nil preserves owns(x) && owns(&state) { s.Send(x) }`, "what Server.Send requires"},
		"nothing learned":   {`checked func F(s Server, x Thing) requires s != nil && x != nil && whenIs(x, func(a *A) bool { return a.X > 0 }) preserves owns(x) && owns(&state) ensures false { s.Send(x) }`, ""},
		"at the start":      {`checked func main() { assert state.N == 0 }`, "can't prove this"},
		"asks too much": {`pure type Job interface { Run() }
pure type R struct { s Server } requires s != nil
checked func (r *R) Run() requires reads(r) && owns(&state) && state.N == 1 { }
checked func F(s Server) requires s != nil { var j Job = &R{s}; j.Run() }`, "Run doesn't"},
		"hidden": {`pure type Job interface { Run(n int) }
pure type R struct { s Server } requires s != nil
checked func (r *R) Run(n int) requires reads(r) preserves owns(&state) { if n > 0 { a := &A{n}; r.s.Send(a) } }
checked func F(s Server) requires s != nil preserves owns(&state) ensures state.N == 3 { a := &A{3}; s.Send(a); var j Job = &R{s}; j.Run(5) }`, "doesn't say so"},
		"hidden from a helper": {`pure type Job interface { Run(n int) }
pure type R struct { s Server } requires s != nil
checked func (r *R) Run(n int) requires reads(r) preserves owns(&state) { if n > 0 { a := &A{n}; r.s.Send(a) } }
checked func W(j Job) requires j != nil { j.Run(5) }
checked func F(s Server) requires s != nil preserves owns(&state) ensures state.N == 3 { a := &A{3}; s.Send(a); var j Job = &R{s}; W(j) }`, "doesn't say so"},
		"hidden by an assertion": {`pure type Job interface { Run(n int) }
pure type R struct { s Server } requires s != nil
checked func (r *R) Run(n int) requires reads(r) preserves owns(&state) { if n > 0 { a := &A{n}; r.s.Send(a) } }
checked func F(s Server) requires s != nil preserves owns(&state) ensures state.N == 3 { a := &A{3}; s.Send(a); var j any = &R{s}; if k, ok := j.(Job); ok { k.Run(5) } }`, "doesn't say so"},
		"hidden twice": {`pure type Job interface { Run(n int) }
pure type R struct { s Server } requires s != nil
checked func (r *R) Run(n int) requires reads(r) preserves owns(&state) { if n > 0 { a := &A{n}; r.s.Send(a) } }
pure type Big interface { Run(n int); Stop() }
checked func (r *R) Stop() { }
checked func F(s Server) requires s != nil preserves owns(&state) ensures state.N == 3 { a := &A{3}; s.Send(a); var j Big = &R{s}; var k Job = j; k.Run(5) }`, "doesn't say so"},
		"hidden in a method value": {`pure type Job interface { Run(n int) }
pure type R struct { s Server } requires s != nil
checked func (r *R) Run(n int) requires reads(r) preserves owns(&state) { if n > 0 { a := &A{n}; r.s.Send(a) } }
checked func F(s Server) requires s != nil preserves owns(&state) ensures state.N == 3 { a := &A{3}; s.Send(a); var j Job = &R{s}; f := j.Run; f(5) }`, "doesn't say so"},
		"through a trusted func": {`trusted func twice(s Server, t Thing) error requires s != nil && t != nil preserves owns(t); checked func F(s Server) requires s != nil preserves owns(&state) { b := &B{1}; twice(s, b) }`, "has to say what happens to state"},
		"whenIs in code":         {`checked func F(x Thing) bool { return whenIs(x, func(a *A) bool { return true }) }`, "whenIs only makes sense in the contract"},
		"never":                  {`checked func F(x Thing) requires whenIs(x, func(n Thing) bool { return true }) { }`, "not an interface"},
		"not an interface":       {`checked func F(x *A) requires whenIs(x, func(n *A) bool { return true }) { }`, "needs an interface"},
	} {
		err := goCheck(ghostsGo + c.src)
		if err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// TestWebsite has the two packages whose model of Kubernetes is a file.
func TestWebsite(t *testing.T) {
	needsKubernetes(t)
	gocube := buildGocube(t)
	for _, args := range [][]string{{gocube, "verify", "./website"}, {gocube, "verify", "./tenant"}, {"go", "vet", "./website", "./tenant"}} {
		cmd := exec.Command(args[0], args[1:]...)
		cmd.Dir = "controllers"
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Errorf("%v: %v\n%s", args[1:], err, out)
		}
	}
}
