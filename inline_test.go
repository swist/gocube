package main

import (
	"strings"
	"testing"
)

const inlineGo = `package p
import (
	"encoding/json"
	"runtime"
	"sync/atomic"
)
var _ = json.Compact
var _ = runtime.GC
var _ atomic.Int64
proof var state int
pure type Server interface {
	Add(n int) error
		preserves owns(&state)
		ensures err != nil && state == old(state) || err == nil && state == old(state) + n
}
`

// TestInline has trusted funcs with a body. An empty want is for what passes.
func TestInline(t *testing.T) {
	// These say something else than Go does, because nobody compares that.
	const store = `trusted func atomic.StoreInt64(addr *int64, val int64) { *addr = val }
`
	for name, c := range map[string]struct{ src, want string }{
		"does what the body says":  {store + `checked func F() int64 ensures result == 7 { x := int64(1); p := &x; atomic.StoreInt64(p, 7); return *p }`, ""},
		"no more than that":        {store + `checked func F() int64 ensures result == 1 { x := int64(1); p := &x; atomic.StoreInt64(p, 7); return *p }`, "what is ensured"},
		"needs what the body does": {store + `checked func F(p *int64) { atomic.StoreInt64(p, 7) }`, "p"},
		"a contract too":           {`trusted func atomic.StoreInt64(addr *int64, val int64) requires addr != nil { *addr = val }`, "a contract or a body"},
		"pure":                     {`trusted pure func runtime.NumCPU() int { return 0 }`, "can't have a body"},
		"calls itself":             {`trusted func runtime.GC() { runtime.GC() }
checked func F() { runtime.GC() }`, "never ends"},
		"a slice": {`trusted func json.Valid(data []byte) bool { return true }
checked func F(x []byte) bool requires reads(x) { return json.Valid(x) }`, "for now"},
	} {
		err := goCheck(inlineGo + c.src)
		if c.want == "" && err != nil && !unused(err) || c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)) {
			t.Errorf("%s: %v", name, err)
		}
	}
}
