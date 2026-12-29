package main

import (
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"
)

var racing = strings.Replace(account, "package p\n", "package p\nimport \"sync\"\nvar _ sync.WaitGroup\n", 1) + `
`

func TestRoutines(t *testing.T) {
	for name, src := range map[string]string{
		"one each":                `checked func F(p, q *Account) preserves owns(p) && owns(q) ensures p.Balance == 1 && q.Balance == 2 { var wg sync.WaitGroup; wg.Go(func() { p.Balance = 1 }); wg.Go(func() { q.Balance = 2 }); wg.Wait() }`,
		"use the other":           `checked func F(p, q *Account) preserves owns(p) && owns(q) ensures p.Balance == 1 && q.Balance == 2 { var wg sync.WaitGroup; wg.Go(func() { p.Balance = 1 }); q.Balance = 2; wg.Wait() }`,
		"both read":               `checked func F(p, a, b *Account) requires reads(p) preserves owns(a) && owns(b) ensures a.Balance == p.Balance && b.Balance == p.Balance { var wg sync.WaitGroup; wg.Go(func() { a.Balance = p.Balance }); wg.Go(func() { Copy(p, b) }); wg.Wait() }`,
		"read next to a reader":   `checked func F(p *Account) int preserves owns(p) ensures result == p.Balance { var wg sync.WaitGroup; wg.Go(func() { x := Peek(p) }); y := p.Balance; wg.Wait(); return y }`,
		"write after wait":        `checked func F(p *Account) preserves owns(p) ensures p.Balance == 3 { var wg sync.WaitGroup; wg.Go(func() { p.Balance = 1 }); wg.Wait(); p.Balance += 2 }`,
		"one after another":       `checked func F(p *Account) preserves owns(p) ensures p.Balance == 3 { var wg sync.WaitGroup; wg.Go(func() { p.Balance = 1 }); wg.Wait(); wg.Go(func() { p.Balance += 2 }); wg.Wait() }`,
		"two groups":              `checked func F(p, q *Account) preserves owns(p) && owns(q) ensures p.Balance == 5 { var a sync.WaitGroup; var b sync.WaitGroup; a.Go(func() { p.Balance = 1 }); b.Go(func() { q.Balance = 2 }); a.Wait(); p.Balance = 5; b.Wait() }`,
		"branches":                `checked func F(p *Account, b bool) preserves owns(p) ensures p.Balance == 1 || p.Balance == 2 { var wg sync.WaitGroup; wg.Go(func() { if b { p.Balance = 1; return }; p.Balance = 2 }); wg.Wait() }`,
		"nested":                  `checked func F(p, q *Account) preserves owns(p) && owns(q) ensures p.Balance == 1 && q.Balance == 2 { var wg sync.WaitGroup; wg.Go(func() { var in sync.WaitGroup; in.Go(func() { p.Balance = 1 }); q.Balance = 2; in.Wait() }); wg.Wait() }`,
		"fire and forget":         `checked func F(p, q *Account) requires owns(p) preserves owns(q) { go Deposit(p, 1); q.Balance = 2 }`,
		"go with a literal":       `checked func F(p *Account) requires owns(p) { go func() { for { p.Balance++ } }() }`,
		"go with changing args":   `checked func F(p *Account) requires owns(p) { n := 1; n = 2; go Deposit(p, n) }`,
		"in a loop":               `checked func F(p *Account, n int) preserves owns(p) requires 0 <= n ensures p.Balance == old(p.Balance) + n { for i := 0; i < n; i++ invariant 0 <= i && i <= n && p.Balance == old(p.Balance) + i { var wg sync.WaitGroup; wg.Go(func() { Deposit(p, 1) }); wg.Wait() } }`,
		"a loop inside":           `checked func F(p *Account, n int) preserves owns(p) requires 0 <= n ensures p.Balance == n { var wg sync.WaitGroup; wg.Go(func() { p.Balance = 0; for i := 0; i < n; i++ invariant 0 <= i && i <= n && p.Balance == i { p.Balance++ } }); wg.Wait() }`,
		"a loop next to it":       `checked func F(p, q *Account, n int) preserves owns(p) && owns(q) ensures p.Balance == 1 { var wg sync.WaitGroup; wg.Go(func() { p.Balance = 1 }); for i := 0; i < n; i++ { q.Balance = i }; wg.Wait() }`,
		"a loop next to a reader": `checked func F(p, q *Account, n int) preserves owns(p) && owns(q) ensures p.Balance == old(p.Balance) { var wg sync.WaitGroup; wg.Go(func() { x := p.Balance; Deposit(q, x) }); for i := 0; i < n; i++ { y := &Account{i}; y.Balance = p.Balance }; wg.Wait() }`,
		"new memory comes back":   `checked func F(p *Pair) preserves owns(p) ensures owns(p.Left) && p.Left.Balance == 4 { var wg sync.WaitGroup; wg.Go(func() { x := Open(4); p.Left = x }); wg.Wait() }`,
		"generic":                 `checked func F[A any](b *Box[A], x A) preserves owns(b) { var wg sync.WaitGroup; wg.Go(func() { SetX(b, x) }); wg.Wait() }`,
		"written before":          `checked func F(p *Account) preserves owns(p) ensures p.Balance == 2 { p.Balance = 1; var wg sync.WaitGroup; wg.Go(func() { p.Balance++ }); wg.Wait() }`,
		"wait for nothing":        `checked func F() { var wg sync.WaitGroup; wg.Wait() }`,
		"never ends":              `checked func F(p *Account) requires owns(p) ensures owns(p) && p.Balance == 7 { var wg sync.WaitGroup; wg.Go(func() { for { p.Balance = 1 } }); wg.Wait() }`,
		"many readers":            `checked func F(p *Account, n int) preserves owns(p) ensures p.Balance == 1 { var wg sync.WaitGroup; for i := 0; i < n; i++ { wg.Go(func() { x := Peek(p) }) }; wg.Wait(); p.Balance = 1 }`,
		"many with their own":     `checked func F(n int) { var wg sync.WaitGroup; for i := 0; i < n; i++ { p := &Account{i}; wg.Go(func() { p.Balance = 1 }) }; wg.Wait() }`,
		"a goroutine waits":       `checked func F(p, q *Account) requires owns(p) && owns(q) { var wg sync.WaitGroup; wg.Go(func() { p.Balance = 1 }); go func() { wg.Wait(); p.Balance++; assert p.Balance == 2 }(); q.Balance = 1 }`,
		"a goroutine waits, back": `checked func F(p *Account) preserves owns(p) ensures p.Balance == 2 { var wg sync.WaitGroup; var out sync.WaitGroup; wg.Go(func() { p.Balance = 1 }); out.Go(func() { wg.Wait(); p.Balance++ }); out.Wait() }`,
		"wait on both paths":      `checked func F(p *Account, b bool) preserves owns(p) { var wg sync.WaitGroup; wg.Go(func() { p.Balance = 1 }); if b { wg.Wait(); return }; wg.Wait() }`,
	} {
		if hangsToo(t, racing+src, name, "go with a literal", "never ends") {
			continue
		}
		if err := goCheck(racing + src); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// unused is an error from Go that has nothing to do with this.
func unused(err error) bool { return strings.Contains(err.Error(), "declared and not used") }

func TestRoutinesReject(t *testing.T) {
	const wg = "var wg sync.WaitGroup; "
	for name, c := range map[string]struct{ src, want string }{
		// Races
		"both write":             {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { p.Balance = 1 }); wg.Go(func() { p.Balance = 2 }); wg.Wait() }`, "possible race"},
		"both write by a call":   {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { Deposit(p, 1) }); wg.Go(func() { Deposit(p, 1) }); wg.Wait() }`, "possible race"},
		"write before wait":      {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { p.Balance = 1 }); p.Balance = 2; wg.Wait() }`, "possible race"},
		"read before wait":       {`checked func F(p *Account) int preserves owns(p) { ` + wg + `wg.Go(func() { p.Balance = 1 }); x := p.Balance; wg.Wait(); return x }`, "possible race"},
		"write next to a reader": {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { x := Peek(p) }); p.Balance = 2; wg.Wait() }`, "may still be reading p"},
		"call next to a reader":  {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { x := Peek(p) }); Deposit(p, 2); wg.Wait() }`, "may still be reading p"},
		"one reads, one writes":  {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { x := Peek(p) }); wg.Go(func() { p.Balance = 2 }); wg.Wait() }`, "may still be reading p"},
		"one writes, one reads":  {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { p.Balance = 2 }); wg.Go(func() { x := Peek(p) }); wg.Wait() }`, "possible race"},
		"two readers, one left":  {`checked func F(p *Account) preserves owns(p) { var a sync.WaitGroup; var b sync.WaitGroup; a.Go(func() { x := Peek(p) }); b.Go(func() { x := Peek(p) }); a.Wait(); p.Balance = 1; b.Wait() }`, "may still be reading p"},
		"through an alias":       {`checked func F(p *Account) preserves owns(p) { q := p; ` + wg + `wg.Go(func() { q.Balance = 1 }); p.Balance = 2; wg.Wait() }`, "possible race"},
		"on one path only":       {`checked func F(p *Account, b bool) preserves owns(p) { ` + wg + `wg.Go(func() { if b { p.Balance = 1 } }); p.Balance = 2; wg.Wait() }`, "possible race"},
		"the wrong group":        {`checked func F(p *Account) preserves owns(p) { var a sync.WaitGroup; var b sync.WaitGroup; a.Go(func() { p.Balance = 1 }); b.Wait(); p.Balance = 2; a.Wait() }`, "possible race"},
		"wait in one branch":     {`checked func F(p *Account, b bool) preserves owns(p) { ` + wg + `wg.Go(func() { p.Balance = 1 }); if b { wg.Wait() }; p.Balance = 2; wg.Wait() }`, "possible race"},
		"after go":               {`checked func F(p *Account) requires owns(p) { go Deposit(p, 1); p.Balance = 2 }`, "possible race"},
		"after go in a branch":   {`checked func F(p *Account, b bool) requires owns(p) { if b { go Deposit(p, 1) }; p.Balance = 2 }`, "possible race"},
		"go in a loop":           {`checked func F(p *Account, n int) requires owns(p) { for i := 0; i < n; i++ { go Deposit(p, 1) } }`, "possible race"},
		"go reads in a loop":     {`checked func F(p *Account, n int) requires owns(p) { for i := 0; i < n; i++ { p.Balance = i; go Peek(p) } }`, "still be reading"},
		"nested against outer":   {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { var in sync.WaitGroup; in.Go(func() { p.Balance = 1 }); in.Wait() }); p.Balance = 2; wg.Wait() }`, "possible race"},
		"nested against inner":   {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { var in sync.WaitGroup; in.Go(func() { p.Balance = 1 }); p.Balance = 3; in.Wait() }); wg.Wait() }`, "possible race"},
		"a changing variable":    {`checked func F(n int) { x := 1; ` + wg + `wg.Go(func() { y := x }); x = 2; wg.Wait() }`, "x changes"},
		"a changing field":       {`checked func F(n int) { x := Account{1}; ` + wg + `wg.Go(func() { y := x.Balance }); x.Balance = 2; wg.Wait() }`, "x changes"},
		"the loop's variable":    {`checked func F(p *Account) preserves owns(p) { for i := 0; i < 3; i++ { ` + wg + `wg.Go(func() { p.Balance = i }); wg.Wait() } }`, "i changes"},
		"assign from inside":     {`checked func F() int { x := 1; ` + wg + `wg.Go(func() { x = 2 }); wg.Wait(); return x }`, "can't change x"},

		// Giving it back
		"never waited for":       {`checked func F(p *Account) requires owns(p) { ` + wg + `wg.Go(func() { p.Balance = 1 }) }`, "may still be running"},
		"early return":           {`checked func F(p *Account, b bool) requires owns(p) { ` + wg + `wg.Go(func() { p.Balance = 1 }); if b { return }; wg.Wait() }`, "may still be running"},
		"inner never waited for": {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { var in sync.WaitGroup; in.Go(func() { p.Balance = 1 }) }); wg.Wait() }`, "may still be running"},
		"returned after go":      {`checked func F(p *Account) preserves owns(p) { go Deposit(p, 1) }`, "possible race"},
		"borrowed after go":      {`checked func F(p *Account) requires reads(p) { go Peek(p) }`, "only borrowed"},
		"returned while read":    {`checked func F(p *Account) preserves owns(p) { go Peek(p) }`, "may still be reading"},
		"inner go keeps reading": {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { go Peek(p) }); wg.Wait() }`, ""},
		"a group in the loop":    {`checked func F(p *Account, n int) preserves owns(p) { for i := 0; i < n; i++ { ` + wg + `wg.Go(func() { x := 1 }) } }`, "same round"},
		"many write":             {`checked func F(p *Account, n int) preserves owns(p) { ` + wg + `for i := 0; i < n; i++ { wg.Go(func() { p.Balance = 1 }) }; wg.Wait() }`, "possible race"},
		"many read, one writes":  {`checked func F(p *Account, n int) preserves owns(p) { ` + wg + `for i := 0; i < n; i++ { p.Balance = 1; wg.Go(func() { x := Peek(p) }) }; wg.Wait() }`, "still be reading"},
		"write before all end":   {`checked func F(p *Account, n int) preserves owns(p) { ` + wg + `for i := 0; i < n; i++ { wg.Go(func() { x := Peek(p) }) }; p.Balance = 1; wg.Wait() }`, "still be reading"},
		"write after break":      {`checked func F(p *Account, n int) preserves owns(p) { ` + wg + `for i := 0; i < n; i++ { wg.Go(func() { x := Peek(p) }); if i == 3 { break } }; p.Balance = 1; wg.Wait() }`, "still be reading"},
		"many never waited for":  {`checked func F(p *Account, n int) requires owns(p) { ` + wg + `for i := 0; i < n; i++ { wg.Go(func() { x := Peek(p) }) } }`, "may still be running"},
		"wait in a loop":         {`checked func F(p *Account, n int) preserves owns(p) { ` + wg + `wg.Go(func() { p.Balance = 1 }); for i := 0; i < n; i++ { wg.Wait(); p.Balance = 2 }; wg.Wait() }`, "only be done once"},
		"wait by a goroutine":    {`checked func F(p *Account) requires owns(p) { ` + wg + `wg.Go(func() { p.Balance = 1 }); go func() { wg.Wait() }(); p.Balance = 2 }`, "possible race"},
		"wait by both":           {`checked func F(p *Account) requires owns(p) { ` + wg + `wg.Go(func() { p.Balance = 1 }); go func() { wg.Wait(); p.Balance = 2 }(); wg.Wait() }`, "nobody else can use it"},
		"start after a waiter":   {`checked func F(p *Account) requires owns(p) { ` + wg + `go func() { wg.Wait() }(); wg.Go(func() { p.Balance = 1 }) }`, "nobody else can use it"},
		"closed inside":          {`checked func F(p *Account) preserves owns(p) { ` + wg + `wg.Go(func() { Close(p) }); wg.Wait() }`, "Close took p"},

		// Knowing too much
		"wrong result":          {`checked func F(p *Account) preserves owns(p) ensures p.Balance == 2 { ` + wg + `wg.Go(func() { p.Balance = 1 }); wg.Wait() }`, "what is ensured"},
		"before it ends":        {`checked func F(p *Account) int requires owns(p) { ` + wg + `wg.Go(func() { for { p.Balance = 1 } }); z := 0; y := 1 / z; wg.Wait(); return y }`, "divisor"},
		"a promise before wait": {`checked func Bad(p *Account) preserves owns(p) ensures 1 == 2 { for { p.Balance = 1 } }; checked func F(p *Account) int requires owns(p) { ` + wg + `wg.Go(func() { Bad(p) }); z := 0; y := 1 / z; wg.Wait(); return y }`, "divisor"},
		"after go for ever":     {`checked func Bad(p *Account) preserves owns(p) ensures 1 == 2 { for { p.Balance = 1 } }; checked func F(p *Account) int requires owns(p) { go Bad(p); z := 0; return 1 / z }`, "divisor"},
		"a check inside":        {`checked func F(n int) int { ` + wg + `wg.Go(func() { if n == 0 { for { } } }); y := 1 / n; wg.Wait(); return y }`, "divisor"},
		"panics inside":         {`checked func F(xs []int) { ` + wg + `wg.Go(func() { x := xs[0] }); wg.Wait() }`, "below the length"},

		// Not a WaitGroup, or not like this
		"pure go":           {`pure func F(n int) int { go Peek(nil); return 1 }`, "only a checked func can start"},
		"pure group":        {`pure func F(n int) int { var wg sync.WaitGroup; return 1 }`, "only a checked func can have"},
		"copy the group":    {`checked func F() { ` + wg + `x := wg }`, "can't be copied"},
		"assign the group":  {`checked func F() { ` + wg + `wg = 1 }`, ""},
		"Add":               {`checked func F() { ` + wg + `wg.Add(1) }`, "does the counting"},
		"inner Go on outer": {`checked func F() { ` + wg + `wg.Go(func() { wg.Go(func() { }) }); wg.Wait() }`, "one of its own"},
		"go on a pure func": {`checked func F() { go Same(nil, nil) }`, "go needs a checked func"},
		"another var":       {`checked func F() { var x sync.Once }`, "isn't supported"},
		"our own sync":      {`checked func F(sync int) { var wg sync.WaitGroup }`, "sync.WaitGroup"},
		"in a func literal": {`checked func F(p *Account) requires owns(p) { f := func(n int) int { go Peek(p); return 1 }; x := f(1); p.Balance = x }`, "still be reading"},
		"a result":          {`checked func F() { ` + wg + `wg.Go(func() { return 1 }); wg.Wait() }`, "no result"},
	} {
		restore := neverEnds(t, racing+c.src, name, "a promise before wait", "after go for ever", "before it ends", "a check inside")
		err := goCheck(racing + c.src)
		restore()
		if err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		} else {
			t.Logf("refused %s: %v", name, err)
		}
	}
	if err := goCheck(strings.Replace(racing, `"sync"`, `sync "example.com/fake"`, 1) + `checked func F() { ` + wg + `wg.Wait() }`); err == nil || !strings.Contains(err.Error(), "plain import") {
		t.Errorf("a fake sync: %v", err)
	}
}

// TestRoutinesRandom writes programs with goroutines and aliases, and works out
// here whether any two that run at the same time clash. The checker must refuse
// those, and must know what the others return.
func TestRoutinesRandom(t *testing.T) {
	r := rand.New(rand.NewPCG(5, 6))
	races := 0
	const programs = 1500
	for range programs {
		type acc struct{ balance int }
		type uses map[*acc]bool // true: writes
		vars := []*acc{{1}, {2}, {3}}
		names := []string{"a", "b", "c"}
		src := "a := &Account{1}; b := &Account{2}; c := &Account{3}; "
		if r.IntN(2) == 0 {
			vars[2] = vars[0]
			src = "a := &Account{1}; b := &Account{2}; c := a; "
		}
		src += "var g sync.WaitGroup; var h sync.WaitGroup; "
		running := map[string][]uses{}
		race := false
		action := func(mine uses) string {
			i, j, n := r.IntN(3), r.IntN(3), r.IntN(9)
			x, y := names[i], names[j]
			write := func(a *acc) *acc { mine[a] = true; return a }
			read := func(a *acc) int { mine[a] = mine[a]; return a.balance }
			switch r.IntN(4) {
			case 0:
				write(vars[i]).balance = n
				return fmt.Sprintf("%s.Balance = %d", x, n)
			case 1:
				write(vars[i]).balance += n
				return fmt.Sprintf("Deposit(%s, %d)", x, n)
			case 2:
				v := read(vars[j]) + n
				write(vars[i]).balance = v
				return fmt.Sprintf("%s.Balance = %s.Balance + %d", x, y, n)
			}
			// Copying to itself would be refused for another reason.
			if vars[i] == vars[j] {
				return ""
			}
			v := read(vars[j])
			write(vars[i]).balance = v
			return fmt.Sprintf("Copy(%s, %s)", y, x)
		}
		clash := func(mine uses) {
			for _, group := range running {
				for _, other := range group {
					for a, w := range mine {
						if w2, both := other[a]; both && (w || w2) {
							race = true
						}
					}
				}
			}
		}
		act := func(mine uses) string {
			for {
				if s := action(mine); s != "" {
					return s
				}
			}
		}
		for range 2 + r.IntN(6) {
			g := []string{"g", "h"}[r.IntN(2)]
			mine := uses{}
			switch r.IntN(5) {
			case 0, 1:
				body := act(mine)
				if r.IntN(2) == 0 {
					body += "; " + act(mine)
				}
				clash(mine)
				running[g] = append(running[g], mine)
				src += fmt.Sprintf("%s.Go(func() { %s }); ", g, body)
			case 2:
				running[g] = nil
				src += g + ".Wait(); "
			default:
				s := act(mine)
				clash(mine)
				src += s + "; "
			}
		}
		i := r.IntN(3)
		src += "g.Wait(); h.Wait(); return " + names[i] + ".Balance"
		run := func(claim int) error {
			_, _, err := process("t.cube", []byte(racing+fmt.Sprintf("checked func F() int ensures result == %d { %s }", claim, src)))
			return err
		}
		err := run(vars[i].balance)
		if race {
			races++
		}
		if race != (err != nil) || race && !strings.Contains(err.Error(), "possible race") {
			t.Fatalf("race %v, returns %d: %v\n%s", race, vars[i].balance, err, src)
		}
		if !race && run(vars[i].balance+1) == nil {
			t.Fatalf("proved the wrong result:\n%s", src)
		}
	}
	if races < programs/5 || races > programs*4/5 {
		t.Errorf("%d of %d programs have a race", races, programs)
	}
	t.Logf("%d of %d programs have a race", races, programs)
}
