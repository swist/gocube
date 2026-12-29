package main

import (
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"
)

var locking = racing + `pure type Counter struct { mu sync.Mutex; Count int; Max int } requires 0 <= Count && Count <= Max
pure type Holder struct { C *Counter }
checked func New() *Counter ensures shared(result) { return &Counter{Count: 0, Max: 9} }
checked func Get(c *Counter) int requires shared(c) ensures 0 <= result { c.mu.Lock(); x := c.Count; c.mu.Unlock(); return x }
checked func Reset(c *Counter) preserves owns(c) ensures c.Count == 0 { c.Count = 0 }
`

func TestLocks(t *testing.T) {
	for name, src := range map[string]string{
		"lock and unlock":        `checked func F(c *Counter) requires shared(c) { c.mu.Lock(); c.Count = 0; c.mu.Unlock() }`,
		"defer":                  `checked func F(c *Counter) int requires shared(c) ensures 0 <= result { c.mu.Lock(); defer c.mu.Unlock(); if c.Count == 3 { return 7 }; return c.Count }`,
		"what it requires":       `checked func F(c *Counter, xs []int) int requires shared(c) { c.mu.Lock(); defer c.mu.Unlock(); if c.Max < len(xs) { return xs[c.Count] }; return 0 }`,
		"make one":               `checked func F() int { c := &Counter{Count: 1, Max: 2}; x := Get(c); return x }`,
		"make one by a func":     `checked func F() int { c := New(); x := Get(c); return x }`,
		"two goroutines":         `checked func F(c *Counter) requires shared(c) { var wg sync.WaitGroup; wg.Go(func() { c.mu.Lock(); c.Count = 0; c.mu.Unlock() }); wg.Go(func() { Get(c) }); c.mu.Lock(); c.Count = 0; c.mu.Unlock(); wg.Wait() }`,
		"defer in a goroutine":   `checked func F(c *Counter) requires shared(c) { go func() { c.mu.Lock(); defer c.mu.Unlock(); c.Count = 0 }() }`,
		"helper with the lock":   `checked func F(c *Counter) requires shared(c) { c.mu.Lock(); Reset(c); c.Max = 0; c.mu.Unlock() }`,
		"helper that unlocks":    `checked func G(c *Counter) requires owns(c) { c.mu.Unlock() }; checked func F(c *Counter) requires shared(c) { c.mu.Lock(); G(c) }`,
		"helper that locks":      `checked func G(c *Counter) requires shared(c) ensures owns(c) && c.Count == 0 { c.mu.Lock(); c.Count = 0 }; checked func F(c *Counter) requires shared(c) { G(c); c.mu.Unlock() }`,
		"in a loop":              `checked func F(c *Counter, n int) requires shared(c) { for i := 0; i < n; i++ { c.mu.Lock(); if c.Count < c.Max { c.Count++ }; c.mu.Unlock() } }`,
		"loop while locked":      `checked func F(c *Counter) requires shared(c) { c.mu.Lock(); for c.Count < c.Max { c.Count++ }; c.mu.Unlock() }`,
		"goroutine waits for it": `checked func F(c *Counter) requires shared(c) { c.mu.Lock(); var wg sync.WaitGroup; wg.Go(func() { c.mu.Lock(); c.Count = 0; c.mu.Unlock() }); c.Count = 0; c.mu.Unlock(); wg.Wait() }`,
		"goroutine helps":        `checked func F(c *Counter) requires shared(c) { c.mu.Lock(); var wg sync.WaitGroup; wg.Go(func() { c.Count = 0 }); wg.Wait(); c.Max = c.Count; c.mu.Unlock() }`,
		"two mutexes":            `checked func F(c, d *Counter) requires shared(c) && shared(d) { c.mu.Lock(); d.mu.Lock(); c.Count = 0; d.Count = 0; d.mu.Unlock(); c.mu.Unlock() }`,
		"through a field":        `checked func F(h Holder) requires shared(h.C) { h.C.mu.Lock(); h.C.Count = 0; h.C.mu.Unlock() }`,
		"new ones are separate":  `checked func F(c *Counter) int requires shared(c) { d := New(); e := &Counter{Count: 0, Max: 0}; if d == e || c == e { z := 0; return 1 / z }; return 1 }`,
		"nobody else has it":     `checked func F() { c := New(); d := New(); c.mu.Lock(); d.mu.Lock(); d.mu.Unlock(); c.mu.Unlock() }`,
		"in a frozen struct":     `pure type Handler struct { c *Counter } requires shared(c); checked func Make() *Handler ensures frozen(result) { return &Handler{c: New()} }; checked func F() { h := Make(); var wg sync.WaitGroup; wg.Go(func() { Get(h.c) }); wg.Go(func() { h.c.mu.Lock(); h.c.Count = 0; h.c.mu.Unlock() }); wg.Wait() }`,
		"never gets there":       `checked func F(c *Counter, ok bool) requires shared(c) && ok { c.mu.Lock(); if !ok { Get(c) }; c.mu.Unlock() }`,
		"preserves shared":       `checked func F(c *Counter) preserves shared(c) { Get(c); Get(c) }`,
	} {
		if hangsToo(t, locking+src, name, "two mutexes", "nobody else has it") {
			continue
		}
		if err := goCheck(locking + src); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestLocksReject(t *testing.T) {
	const shared = "checked func F(c *Counter) requires shared(c) { "
	for name, c := range map[string]struct{ src, want string }{
		// Without the lock
		"write":                {shared + `c.Count = 0 }`, "possible race: can't prove that c may be written to here\n    c is shared, so lock c.mu first"},
		"read":                 {shared + `x := c.Count }`, "lock c.mu first"},
		"read a new one":       {`checked func F() { c := New(); x := c.Count }`, "lock c.mu first"},
		"after unlock":         {shared + `c.mu.Lock(); c.mu.Unlock(); c.Count = 0 }`, "c was unlocked on line"},
		"lock another":         {`checked func F(c, d *Counter) requires shared(c) && shared(d) { d.mu.Lock(); c.Count = 0; d.mu.Unlock() }`, "lock c.mu first"},
		"in a goroutine":       {shared + `var wg sync.WaitGroup; wg.Go(func() { c.Count = 0 }); wg.Wait() }`, "lock c.mu first"},
		"next to a goroutine":  {shared + `var wg sync.WaitGroup; wg.Go(func() { c.mu.Lock(); c.Count = 0; c.mu.Unlock() }); c.Count = 1; wg.Wait() }`, "lock c.mu first"},
		"helper wants it":      {shared + `Reset(c) }`, "lock c.mu first"},
		"lent to a goroutine":  {shared + `c.mu.Lock(); var wg sync.WaitGroup; wg.Go(func() { x := c.Count }); c.mu.Unlock(); wg.Wait() }`, "can't unlock c.mu here"},
		"given to a goroutine": {shared + `c.mu.Lock(); var wg sync.WaitGroup; wg.Go(func() { c.Count = 0 }); c.mu.Unlock(); wg.Wait() }`, "possible race"},
		"locked on one path":   {`checked func F(c *Counter, b bool) requires shared(c) { if b { c.mu.Lock() }; c.Count = 0; c.mu.Unlock() }`, "lock c.mu first"},
		"not known as shared":  {`checked func F(c *Counter) { c.mu.Lock(); c.mu.Unlock() }`, "requires shared(c)"},
		"passed on unknown":    {`checked func F(c *Counter) { Get(c) }`, "shared(c)"},
		"made up":              {`checked func F(c *Counter) ensures shared(c) { }`, "shared(c)"},
		"nil":                  {`checked func F() *Counter ensures shared(result) { return nil }`, "shared(nil)"},

		// Unlocking
		"forgotten":              {shared + `c.mu.Lock() }`, "still locked"},
		"forgotten on one path":  {`checked func F(c *Counter, b bool) requires shared(c) { c.mu.Lock(); if b { return }; c.mu.Unlock() }`, "still locked"},
		"forgotten in a loop":    {`checked func F(c *Counter, n int) requires shared(c) { for i := 0; i < n; i++ { c.mu.Lock() } }`, "still locked"},
		"forgotten in goroutine": {shared + `var wg sync.WaitGroup; wg.Go(func() { c.mu.Lock() }); wg.Wait() }`, "still locked"},
		"forgotten in go":        {shared + `go func() { c.mu.Lock() }() }`, "still locked"},
		"given to go":            {shared + `c.mu.Lock(); go func() { c.Count = 0 }() }`, "still locked"},
		"kept by a helper":       {`checked func F(c *Counter) requires owns(c) { }`, "still locked"},
		"forgotten new one":      {`checked func F() { c := New(); c.mu.Lock() }`, "still locked"},
		"unlock twice":           {shared + `c.mu.Lock(); c.mu.Unlock(); c.mu.Unlock() }`, "already unlocked on line"},
		"unlock and defer":       {shared + `c.mu.Lock(); defer c.mu.Unlock(); c.mu.Unlock() }`, "isn't locked any more"},
		"unlock first":           {shared + `c.mu.Unlock() }`, "would crash"},
		"defer in a loop":        {`checked func F(c *Counter, n int) requires shared(c) { for i := 0; i < n; i++ { c.mu.Lock(); defer c.mu.Unlock() } }`, "defer only runs"},
		"unlock what is read":    {`checked func F(c *Counter) requires reads(c) { c.mu.Unlock() }`, "can't unlock it"},

		// Deadlocks
		"lock twice":             {shared + `c.mu.Lock(); c.mu.Lock(); c.mu.Unlock() }`, "deadlock"},
		"lock twice by an alias": {shared + `d := c; c.mu.Lock(); d.mu.Lock(); c.mu.Unlock() }`, "deadlock"},
		"call with the lock":     {shared + `c.mu.Lock(); Get(c); c.mu.Unlock() }`, "possible deadlock: Get may lock c.mu"},
		"lock a held one":        {`checked func F(c *Counter) preserves owns(c) { c.mu.Lock() }`, "deadlock"},
		"wait with the lock":     {shared + `c.mu.Lock(); var wg sync.WaitGroup; wg.Go(func() { c.mu.Lock(); c.mu.Unlock() }); wg.Wait(); c.mu.Unlock() }`, "deadlock: this waits"},
		"wait for a call":        {shared + `c.mu.Lock(); var wg sync.WaitGroup; wg.Go(func() { Get(c) }); wg.Wait(); c.mu.Unlock() }`, "deadlock: this waits"},
		"wait for a nested one":  {shared + `c.mu.Lock(); var wg sync.WaitGroup; wg.Go(func() { var in sync.WaitGroup; in.Go(func() { Get(c) }); in.Wait() }); wg.Wait(); c.mu.Unlock() }`, "deadlock: this waits"},

		// Knowing too much
		"breaks the promise":    {shared + `c.mu.Lock(); c.Count++; c.mu.Unlock() }`, "what Counter requires"},
		"remembers across":      {`checked func F(c *Counter) int requires shared(c) ensures result == 0 { c.mu.Lock(); c.Count = 0; c.mu.Unlock(); c.mu.Lock(); defer c.mu.Unlock(); return c.Count }`, "what is ensured"},
		"remembers the new one": {`checked func F() int ensures result == 1 { c := &Counter{Count: 1, Max: 2}; x := Get(c); return x }`, "what is ensured"},
		"makes a bad one":       {`checked func F() { c := &Counter{Count: 3, Max: 2} }`, "what Counter requires"},

		// The mutex itself
		"copy the struct":    {shared + `c.mu.Lock(); x := *c; c.mu.Unlock() }`, "copy the mutex"},
		"overwrite it":       {shared + `c.mu.Lock(); *c = Counter{Count: 0, Max: 0}; c.mu.Unlock() }`, "copy the mutex"},
		"take the mutex":     {shared + `c.mu.Lock(); x := c.mu; c.mu.Unlock() }`, "isn't a value"},
		"by value":           {`checked func F(c Counter) { }`, "must not be copied"},
		"in a slice":         {`checked func F(c []Counter) { }`, "must not be copied"},
		"in a struct":        {`pure type T struct { C Counter }`, "must not be copied"},
		"as a type argument": {`checked func F(b *Box[Counter]) { }`, "must not be copied"},
		"through a generic":  {`checked func G[A any](p, q *A) preserves owns(p) && owns(q) { *p = *q }; checked func F(c, d *Counter) preserves owns(c) && owns(d) { G(c, d) }`, "type argument"},
		"as a variable":      {`checked func F() { c := Counter{Count: 0, Max: 0}; d := c }`, "copy the mutex"},
		"in requires":        {`pure type T struct { mu sync.Mutex; X int } requires mu == mu`, "isn't a value"},
		"two in one":         {`pure type T struct { a sync.Mutex; b sync.Mutex; X int }`, "only have one mutex"},
		"shared without one": {`checked func F(p *Account) requires shared(p) { }`, "sync.Mutex"},
		"another lock":       {`pure type T struct { a sync.Once }`, "isn't supported"},
		"TryLock":            {shared + `c.mu.TryLock() }`, "only Lock and Unlock"},
		"defer it too late":  {shared + `defer c.mu.Unlock(); defer Get(c); c.mu.Lock() }`, "locked"},
		"pure lock":          {`pure func F(c *Counter) int { c.mu.Lock(); return 1 }`, "only a checked func"},
		"shared in the body": {shared + `x := shared(c) }`, "contract of a checked func"},
		"undefined":          {`checked func F() { Nope() }`, "undefined"},
	} {
		err := goCheck(locking + c.src)
		if err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		} else {
			t.Logf("refused %s: %v", name, err)
		}
	}
}

// TestLocksRandom writes programs with goroutines that share two counters under
// several names. A program is fine if every access is under the right lock, no
// lock is taken twice, and all are given back.
func TestLocksRandom(t *testing.T) {
	mayHang(t) // it holds two locks in any order
	r := rand.New(rand.NewPCG(7, 8))
	fine := 0
	const programs = 1500
	for range programs {
		alias := []int{0, 1, r.IntN(2)}
		names := []string{"a", "b", "c"}
		good := true
		body := func() string {
			locked := map[int]bool{}
			out := ""
			for range 1 + r.IntN(2) {
				i := r.IntN(3)
				x, k := names[i], alias[i]
				if r.IntN(12) > 0 {
					good = good && !locked[k]
					locked[k] = true
					out += x + ".mu.Lock(); "
				}
				for range r.IntN(3) {
					j := i
					if r.IntN(12) == 0 {
						j = r.IntN(3)
					}
					good = good && locked[alias[j]]
					out += names[j] + ".Count = 0; "
				}
				if r.IntN(12) > 0 {
					good = good && locked[k]
					locked[k] = false
					out += x + ".mu.Unlock(); "
				}
			}
			for _, l := range locked {
				good = good && !l
			}
			return out
		}
		src := fmt.Sprintf("a := &Counter{Count: 0, Max: 9}; b := &Counter{Count: 0, Max: 9}; c := %s; var g sync.WaitGroup; ", names[alias[2]])
		for range 1 + r.IntN(3) {
			src += "g.Go(func() { " + body() + "}); "
		}
		src += body() + "g.Wait()"
		_, _, err := process("t.cube", []byte(locking+"checked func F() { "+src+" }"))
		if good != (err == nil) {
			t.Fatalf("good %v: %v\n%s", good, err, src)
		}
		if good {
			fine++
		}
	}
	if fine < programs/5 || fine > programs*4/5 {
		t.Errorf("%d of %d programs are fine", fine, programs)
	}
	t.Logf("%d of %d programs are fine", fine, programs)
}
