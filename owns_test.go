package main

import (
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"
)

const account = prelude + `pure type Account struct { Balance int }
pure type Pair struct { Left, Right *Account }
pure type Slot struct { Length, Index int } requires 0 <= Index && Index < Length
pure type Outer struct { In Slot; N int }
pure type Box[A any] struct { X A }
data Option[A any] { None(); Some(x A) }
data Bag { Empty(); Add(x int, rest Bag); Swap(x, y int, rest Bag) Add(x, Add(y, rest)) == Add(y, Add(x, rest)) }
pure func Same(a, b *Account) bool { return a == b }
checked func Deposit(acc *Account, n int) preserves owns(acc) ensures acc.Balance == old(acc.Balance) + n { acc.Balance += n }
checked func Peek(acc *Account) int requires reads(acc) ensures result == acc.Balance { return acc.Balance }
checked func Open(n int) *Account ensures owns(result) && result.Balance == n { return &Account{Balance: n} }
checked func Close(acc *Account) requires owns(acc) { }
checked func Two(a, b *Account) preserves owns(a) && owns(b) { a.Balance = 1; b.Balance = 2 }
checked func Copy(from, to *Account) requires reads(from) preserves owns(to) ensures to.Balance == from.Balance { to.Balance = from.Balance }
checked func ReadTwo(a, b *Account) int requires reads(a) && reads(b) ensures result == a.Balance - b.Balance { return a.Balance - b.Balance }
checked func SetX[A any](b *Box[A], x A) preserves owns(b) { b.X = x }
`

func TestOwns(t *testing.T) {
	for name, src := range map[string]string{
		"write and read":            `checked func F(p *Account) int preserves owns(p) ensures result == 3 { p.Balance = 3; return p.Balance }`,
		"star":                      `checked func F(p *int) preserves owns(p) ensures *p == old(*p) + 1 { *p = *p + 1 }`,
		"star plus plus":            `checked func F(p *int) preserves owns(p) ensures *p == old(*p) + 1 { *p++ }`,
		"whole struct":              `checked func F(p *Account) preserves owns(p) ensures p.Balance == 4 { *p = Account{4} }`,
		"an alias in a variable":    `checked func F(p *Account) preserves owns(p) ensures p.Balance == 4 { q := p; q.Balance = 4 }`,
		"an alias by a check":       `checked func F(p, q *Account) preserves owns(p) ensures p != q || p.Balance == 4 { if p == q { q.Balance = 4 } }`,
		"separate, so unchanged":    `checked func F(p, q *Account) preserves owns(p) && owns(q) ensures p.Balance == old(p.Balance) { Deposit(q, 1) }`,
		"separate, so different":    `checked func F(p, q *Account) int requires owns(p) && owns(q) { if p == q { z := 0; return 1 / z }; return 1 }`,
		"reading keeps it":          `checked func F(p *Account) int preserves owns(p) requires p.Balance == 5 ensures result == 5 && p.Balance == 5 { x := Peek(p); return x }`,
		"read one twice":            `checked func F(p *Account) int requires reads(p) ensures result == p.Balance - p.Balance { return ReadTwo(p, p) }`,
		"owned isn't nil":           `checked func F(p *Account) int requires owns(p) { if p == nil { z := 0; return 1 / z }; return 1 }`,
		"nil":                       `checked func F(n int) *Account ensures result == nil { return nil }`,
		"nil first":                 `checked func F(n int) *Account ensures nil == result { return nil }`,
		"make one":                  `checked func F() int ensures result == 5 { p := Open(3); Deposit(p, 2); return Peek(p) }`,
		"new is separate":           `checked func F(p *Account) preserves owns(p) ensures p.Balance == old(p.Balance) { q := &Account{1}; q.Balance = 9 }`,
		"new is unlike the old":     `checked func F(p *Account) int requires owns(p) { q := &Account{1}; if Same(p, q) { z := 0; return 1 / z }; return 1 }`,
		"return a call":             `checked func F() *Account ensures owns(result) { return Open(3) }`,
		"store a call":              `checked func F(p *Account) preserves owns(p) ensures p.Balance == 7 { q := Open(7); p.Balance = Peek(q) }`,
		"close it":                  `checked func F(p *Account) requires owns(p) { Close(p) }`,
		"close on one path":         `checked func F(p *Account, b bool) requires owns(p) { if b { Close(p) } else { p.Balance = 1 } }`,
		"through a field":           `checked func F(p Pair) preserves owns(p.Left) ensures p.Left.Balance == 2 { p.Left.Balance = 2 }`,
		"through two pointers":      `checked func F(p *Pair) preserves owns(p) && owns(p.Left) ensures p.Left.Balance == 2 { p.Left.Balance = 2 }`,
		"swap pointers":             `checked func F(p *Pair) requires owns(p) && owns(p.Left) ensures owns(p) && owns(p.Right) { q := p.Left; p.Left = p.Right; p.Right = q }`,
		"field of a variable":       `pure func F(n int) int ensures result == n + 1 { a := Account{n}; a.Balance++; return a.Balance }`,
		"field in a pure loop":      `pure func F(n int) int requires n >= 0 { a := Account{0}; for a.Balance < n { a.Balance++ }; return a.Balance }`,
		"nested field":              `checked func F(p *Outer) preserves owns(p) ensures p.In.Index == 0 && p.N == old(p.N) { p.In.Index = 0 }`,
		"a struct stays valid":      `checked func F(p *Slot, xs []int) int preserves owns(p) requires len(xs) == p.Length { p.Index = 0; return xs[p.Index] }`,
		"copies are separate":       `checked func F(p *Account) int preserves owns(p) requires p.Balance == 1 ensures result == 1 { c := *p; p.Balance = 9; return c.Balance }`,
		"generic":                   `checked func F(b *Box[int]) preserves owns(b) { SetX(b, 3) }`,
		"generic for any":           `checked func F[A any](b *Box[A], x A) preserves owns(b) { SetX(b, x) }`,
		"loop":                      `checked func F(p *Account, n int) preserves owns(p) requires 0 <= n ensures p.Balance == old(p.Balance) + n { for i := 0; i < n; i++ invariant 0 <= i && i <= n && p.Balance == old(p.Balance) + i { Deposit(p, 1) } }`,
		"loop that only reads":      `checked func F(p *Account, n int) preserves owns(p) ensures p.Balance == old(p.Balance) { i := 0; for i < n { i += Zero(p) } }`,
		"range":                     `checked func F(p *Account, xs []int) preserves owns(p) { for _, x := range xs { p.Balance += x } }`,
		"for ever":                  `checked func F(p *Account) requires owns(p) { for { p.Balance++ } }`,
		"break":                     `checked func F(p *Account) requires owns(p) ensures owns(p) && p.Balance == 3 { for { p.Balance = 3; break } }`,
		"recursion":                 `checked func F(p *Account, n int) preserves owns(p) { if n > 0 { p.Balance++; F(p, n - 1) } }`,
		"switch":                    `checked func F(p *Account, o Option[int]) preserves owns(p) { switch o { case Some(x): p.Balance = x; case None(): p.Balance = 0 } }`,
		"wraps like Go":             `checked func F(p *Account) preserves owns(p) ensures p.Balance == old(p.Balance) { p.Balance++; p.Balance-- }`,
		"early return":              `checked func F(p *Account) preserves owns(p) { if p.Balance == 0 { return }; p.Balance = 100 / p.Balance }`,
		"no result, one line":       `checked func F() { }`,
		"pointers are plain values": `pure func F(p, q *Account) bool ensures result == (p == q) { return p == q }`,
		"take what is there":        `checked func F(p *Account, n int) preserves owns(p) requires 0 <= n && n <= p.Balance ensures 0 <= p.Balance && p.Balance <= old(p.Balance) { p.Balance -= n }`,
		"a parameter moves on":      `checked func F(p *Account) preserves owns(p) ensures p.Balance == old(p.Balance) { p = Open(3); p.Balance = 4 }`,
		"call in an if":             `checked func F(p *Account) int preserves owns(p) ensures result == p.Balance { if x := Peek(p); x > 0 { return x }; return p.Balance }`,
		"close and break":           `checked func F(p *Account) requires owns(p) { for { Close(p); break } }`,
		"old in plain Go":           `func old(x int) int { return x }`,
		"checked as a name":         `var checked = 1`,
		"params with stars":         `pure func F(a, b *Account, n int, f func(p *Account) *int) bool { return a == b }`,
	} {
		src = strings.ReplaceAll(src, "Zero(p)", "p.Balance")
		if hangsToo(t, account+src, name, "loop that only reads", "for ever") {
			continue
		}
		if err := goCheck(account + src); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestOwnsReject(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		// Without the right to
		"write unowned":       {`checked func F(p *Account) { p.Balance = 1 }`, "holds  nothing"},
		"read unowned":        {`checked func F(p *Account) int { return p.Balance }`, "holds  nothing"},
		"write read-only":     {`checked func F(p *Account) requires reads(p) { p.Balance = 1 }`, "may only read"},
		"pass on read-only":   {`checked func F(p *Account) requires reads(p) { Deposit(p, 1) }`, "requires says reads"},
		"give back read-only": {`checked func F(p *Account) requires reads(p) ensures owns(p) { }`, "already held"},
		"make up ownership":   {`checked func F(p *Account) ensures owns(p) { }`, "what is ensured"},
		"owns inside":         {`checked func F(p *Pair) preserves owns(p) { p.Left.Balance = 1 }`, "may be written to"},
		"nil has nothing":     {`checked func F() { p := Nothing(); p.Balance = 1 }`, ""},

		// Aliases
		"one as two":                {`checked func F(p *Account) preserves owns(p) { Two(p, p) }`, "used twice"},
		"one as two by a name":      {`checked func F(p *Account) preserves owns(p) { q := p; Two(p, q) }`, "used twice"},
		"read and written":          {`checked func F(p *Account) preserves owns(p) { Copy(p, p) }`, "the same call also reads it"},
		"written and read":          {`checked func Yp(to, from *Account) preserves owns(to) requires reads(from) { }; checked func F(p *Account) preserves owns(p) { Yp(p, p) }`, "used twice"},
		"maybe the same":            {`checked func F(p, q *Account) preserves owns(p) ensures p.Balance == old(p.Balance) { if p != q { return }; q.Balance = 4 }`, "what is ensured"},
		"readers may be the same":   {`checked func F(p, q *Account) int requires reads(p) && reads(q) { if p == q { return 1 / 0 }; return 1 }`, "divisor"},
		"owns twice":                {`checked func F(p *Account) requires owns(p) && owns(p) { }`, "can't be held twice"},
		"a change through an alias": {`checked func F(p *Account) preserves owns(p) ensures p.Balance == old(p.Balance) { q := p; q.Balance++ }`, "what is ensured"},
		"two fields, one place":     {`checked func F(p Pair) requires owns(p.Left) { p.Right.Balance = 1 }`, "may be written to"},
		"pointers may be equal":     {`checked func F(p, q *Account) int { if p == q { return 1 / 0 }; return 1 }`, "divisor"},

		// After giving it away
		"use after close":       {`checked func F(p *Account) requires owns(p) { Close(p); p.Balance = 1 }`, "Close took p on line 20"},
		"close twice":           {`checked func F(p *Account) requires owns(p) { Close(p); Close(p) }`, "Close took p on line 20"},
		"read after close":      {`checked func F(p *Account) int requires owns(p) { Close(p); return p.Balance }`, "Close took p on line 20"},
		"close, then return it": {`checked func F(p *Account) preserves owns(p) { Close(p) }`, "Close took p on line 20"},
		"closed on one path":    {`checked func F(p *Account, b bool) preserves owns(p) { if b { Close(p) } }`, "Close took p on line 20"},
		"closed in a loop":      {`checked func F(p *Account) requires owns(p) { for { Close(p) } }`, "next round"},
		"alias after close":     {`checked func F(p *Account) requires owns(p) { q := p; Close(p); q.Balance = 1 }`, "Close took"},

		// Forgotten
		"forgot to give back": {`checked func G(p *Account) requires owns(p) { p.Balance = 1 }; checked func F(p *Account) requires owns(p) { G(p); p.Balance = 2 }`, "G took p on line 20, and its ensures doesn't give it back"},
		"forgot the new one":  {`checked func G() *Account { return &Account{1} }; checked func F() int { p := G(); return p.Balance }`, "holds  nothing"},
		"ensures unowned":     {`checked func F(p *Account) requires owns(p) ensures p.Balance == 1 { p.Balance = 1 }`, "holds  nothing"},
		"requires unowned":    {`checked func F(p *Account) requires p.Balance == 1 { }`, "holds  nothing"},
		"requires too early":  {`checked func F(p *Account) requires p.Balance == 1 && owns(p) { }`, "holds  nothing"},

		"closed before continue": {`checked func F(p *Account, n int) requires owns(p) { for i := 0; i < n; i++ { if i == 3 { Close(p); continue }; p.Balance = i } }`, "next round"},
		"closed before break":    {`checked func F(p *Account, n int) requires owns(p) { for i := 0; i < n; i++ { if i == 3 { Close(p); break } }; p.Balance = 1 }`, "Close took p"},

		// Wrong values
		"the new one isn't p":       {`checked func F(p *Account) preserves owns(p) ensures p.Balance == 4 { p = Open(3); p.Balance = 4 }`, "what is ensured"},
		"a copy isn't the original": {`checked func F(p *Account) preserves owns(p) ensures p.Balance == 4 { c := *p; c.Balance = 4 }`, "what is ensured"},
		"changed after capture":     {`pure func F(n int) int { a := Account{1}; f := func(x int) int { return a.Balance }; a.Balance = 2; return f(0) }`, "a changes"},
		"changed in a literal":      {`pure func F(n int) int { a := Account{1}; f := func(x int) int { a.Balance = 2; return 1 }; return f(0) }`, "func literal"},
		"pure loop forgets":         {`pure func F(n int) int ensures result == 0 { a := Account{0}; for i := 0; i < n; i++ { a.Balance++ }; return a.Balance }`, "what is ensured"},
		"wrong sum":                 {`checked func F(p *Account) preserves owns(p) ensures p.Balance == old(p.Balance) + 1 { p.Balance += 2 }`, "what is ensured"},
		"a call changes it":         {`checked func F(p *Account) int preserves owns(p) ensures result == old(p.Balance) { Deposit(p, 1); return p.Balance }`, "what is ensured"},
		"unspecified":               {`checked func G(p *Account) preserves owns(p) { }; checked func F(p *Account) preserves owns(p) ensures p.Balance == old(p.Balance) { G(p) }`, "what is ensured"},
		"take too much":             {`checked func F(p *Account, n int) preserves owns(p) requires 0 <= p.Balance ensures 0 <= p.Balance { p.Balance -= n }`, "what is ensured"},
		"take less than nothing":    {`checked func F(p *Account, n int) preserves owns(p) requires n <= p.Balance ensures 0 <= p.Balance { p.Balance -= n }`, "what is ensured"},
		"overflow":                  {`checked func F(p *Account) preserves owns(p) ensures p.Balance > old(p.Balance) { p.Balance++ }`, "what is ensured"},
		"loop forgets":              {`checked func F(p *Account, n int) preserves owns(p) ensures p.Balance == old(p.Balance) { for i := 0; i < n; i++ { p.Balance++ } }`, "what is ensured"},
		"bad invariant":             {`checked func F(p *Account, n int) preserves owns(p) requires p.Balance == 0 { for i := 0; i < n; i++ invariant p.Balance == 0 { p.Balance++ } }`, "keeps this invariant"},
		"pointer moves in loop":     {`checked func F(p, q *Account) preserves owns(p) && owns(q) ensures p.Balance == old(p.Balance) { r := p; for i := 0; i < 2; i++ { r.Balance = 1; r = q } }`, ""},
		"doesn't decrease":          {`checked func F(p *Account) preserves owns(p) { for p.Balance > 0 decreases p.Balance { p.Balance++ } }`, "gets smaller"},
		"breaks a struct":           {`checked func F(p *Slot) preserves owns(p) { p.Index = p.Length }`, "what Slot requires"},
		"breaks a variable":         {`pure func F(s Slot) Slot { s.Length = 0; return s }`, "what Slot requires"},
		"breaks a nested one":       {`checked func F(p *Outer) preserves owns(p) { p.In.Index = -1 }`, "what Slot requires"},
		"requires not met":          {`checked func G(n int) requires n > 0 { }; checked func F(n int) { G(n) }`, "what G requires"},
		"requires on memory":        {`checked func G(p *Account) preserves owns(p) requires p.Balance > 0 { }; checked func F(p *Account) preserves owns(p) { p.Balance = 0; G(p) }`, "what G requires"},
		"recursion proves false":    {`checked func G() int ensures result == 1 && result == 2 { return G() }; pure func F(n int) int { return G() }`, "only a checked func can call it"},
		"wrong type":                {`checked func F(p *Account) preserves owns(p) { p.Balance = true }`, "type mismatch"},
		"wrong pointer":             {`checked func F(p *Account, b *Box[int]) { p = b }`, "type mismatch"},
		"missing return":            {`checked func F(b bool) int { if b { return 1 } }`, "has a result"},
		"no result to return":       {`checked func F() { return 1 }`, "has no result"},
		"no result to keep":         {`checked func F(p *Account) requires owns(p) { x := Close(p) }`, "no result"},

		// The theory stays pure
		"pure load":              {`pure func F(p *Account) int { return p.Balance }`, "only a checked func can look"},
		"pure star":              {`pure func F(p *int) int { return *p }`, "only a checked func can look"},
		"pure store":             {`pure func F(p *Account) int { p.Balance = 1; return 1 }`, "only a checked func can look"},
		"pure address":           {`pure func F(n int) *Account { return &Account{n} }`, "only a checked func can make"},
		"pure owns":              {`pure func F(p *Account) int requires owns(p) { return 1 }`, "contract of a checked func"},
		"proof load":             {`proof P(p *Account) p.Balance == p.Balance { return Stay(1) }`, "only a checked func can look"},
		"proof calls checked":    {`proof P(p *Account) int { return Peek(p) }`, "only a checked func can call it"},
		"checked as a value":     {`checked func F() { f := Peek }`, "line of its own"},
		"in a contract":          {`checked func F(p *Account) requires reads(p) && Peek(p) == 1 { }`, "a contract can't use it"},
		"in a func literal":      {`checked func F(p *Account) func(int) int requires owns(p) { return func(n int) int { return p.Balance } }`, "can't prove that p may be read"},
		"load in a func literal": {`checked func F(p *Account) requires owns(p) { f := func(n int) int { return p.Balance }; p.Balance = 1; assert f(1) == 2 }`, "may be read here"},
		"nested call":            {`checked func Take(p *Account) int requires owns(p) { return 1 }; checked func F(p *Account) int requires owns(p) { return Take(p) + 1 }`, "line of its own"},
		"owns under or":          {`checked func F(p *Account) requires !owns(p) { }`, "joined to other conditions with &&"},
		"owns under not":         {`checked func F(p *Account) requires !owns(p) { }`, "joined to other conditions with &&"},
		"owns in the body":       {`checked func F(p *Account) requires owns(p) { b := owns(p) }`, "contract of a checked func"},
		"old in the body":        {`checked func F(p *Account) requires owns(p) { b := old(p.Balance) }`, "old only makes sense"},
		"old in requires":        {`checked func F(p *Account) requires owns(p) && old(p.Balance) == 1 { }`, "old only makes sense"},
		"owns an int":            {`checked func F(n int) requires owns(n) { }`, "needs a pointer"},
		"pointer to any":         {`checked func F(p *any) { }`, "any can't be used"},
		"our own old":            {`pure func old(x int) int { return x }; checked func F(p *Account) preserves owns(p) { }`, "old is declared"},
		"call moves the place":   {`checked func G(p *Pair) int preserves owns(p) { return 1 }; checked func F(p *Pair) preserves owns(p) && owns(p.Left) { p.Left.Balance = G(p) }`, "line of its own"},
		"paths aren't respected": {`checked func F(b Bag) int { switch b { case Empty(): return 0 case Add(x, rest): return x case Swap(x, y, rest)(i): return 1 } }`, "has paths in it"},
		"defer":                  {`checked func F(p *Account) preserves owns(p) { defer Close(p) }`, "Close took p"},
		"method":                 {`checked func (p *Account) F() { p.Balance = 1 }`, "holds  nothing"},
		"useless call":           {`checked func F() { Same(nil, nil) }`, "does nothing"},
		"nil without a type":     {`checked func F() { p := nil }`, "nil has no type"},
	} {
		src := strings.ReplaceAll(c.src, "Nothing()", "Nil()")
		if strings.Contains(src, "Nil()") {
			src = "checked func Nil() *Account ensures result == nil { return nil }\n" + src
		}
		err := goCheck(account + src)
		if err == nil {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		} else {
			t.Logf("refused %s: %v", name, err)
		}
	}
}

// TestOwnsRandom writes programs with many aliases, and runs them here as well.
// The checker must accept what they really return, and nothing else. It must
// refuse to touch an account that is closed, whichever name is used for it.
func TestOwnsRandom(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	refused := 0
	for range 1500 {
		type acc struct {
			balance int
			closed  bool
		}
		vars := []*acc{{balance: 1}, {balance: 2}, {balance: 3}}
		names := []string{"a", "b", "c"}
		src := "a := &Account{1}; b := Open(2); c := &Account{3}; "
		bad := false
		use := func(i int) *acc {
			bad = bad || vars[i].closed
			return vars[i]
		}
		var step func(depth int) string
		step = func(depth int) string {
			i, j, n := r.IntN(3), r.IntN(3), r.IntN(9)
			x, y := names[i], names[j]
			switch r.IntN(10) {
			case 0, 1:
				vars[i] = vars[j]
				return fmt.Sprintf("%s = %s", x, y)
			case 2:
				use(i).balance = n
				return fmt.Sprintf("%s.Balance = %d", x, n)
			case 3:
				use(i).balance = use(j).balance + n
				return fmt.Sprintf("%s.Balance = %s.Balance + %d", x, y, n)
			case 4:
				use(i).balance += n
				return fmt.Sprintf("Deposit(%s, %d)", x, n)
			case 5:
				bad = bad || vars[i] == vars[j]
				use(i).balance = use(j).balance
				return fmt.Sprintf("Copy(%s, %s)", y, x)
			case 6:
				bad = bad || vars[i] == vars[j]
				use(i).balance = 1
				use(j).balance = 2
				return fmt.Sprintf("Set(%s, %s)", x, y)
			case 7:
				vars[i] = &acc{balance: n}
				return fmt.Sprintf("%s = Open(%d)", x, n)
			case 8:
				if r.IntN(3) > 0 {
					break
				}
				use(i).closed = true
				return fmt.Sprintf("Close(%s)", x)
			case 9:
				// Only the branch that runs counts, and the checker knows which.
				if depth > 0 || vars[i] != vars[j] {
					break
				}
				return fmt.Sprintf("if %s == %s { %s }", x, y, step(1))
			}
			return "d := 0; d++"
		}
		for range 2 + r.IntN(7) {
			s := step(0)
			if strings.HasPrefix(s, "d :=") {
				continue
			}
			src += strings.ReplaceAll(s, "d := 0; d++", "") + "; "
		}
		i := r.IntN(3)
		want := use(i).balance
		run := func(claim int) error {
			_, _, err := process("t.cube", []byte(account+`checked func Set(a, b *Account) preserves owns(a) && owns(b) ensures a.Balance == 1 && b.Balance == 2 { a.Balance = 1; b.Balance = 2 }
checked func F() int ensures result == `+fmt.Sprint(claim)+` { `+src+`return `+names[i]+`.Balance }`))
			return err
		}
		err := run(want)
		if bad {
			refused++
		}
		if bad != (err != nil) {
			t.Fatalf("returns %d, bad %v: %v\n%s", want, bad, err, src)
		}
		if !bad && run(want+1) == nil {
			t.Fatalf("proved the wrong result:\n%s", src)
		}
	}
	if refused < 300 || refused > 1200 {
		t.Errorf("refused %d of 1500", refused)
	}
}

// Sums are simplified before the prover sees them. With ints of 3 bits, that must
// never refute something that can happen. The constants stay small enough to fit.
func TestSums(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 4))
	wrap := func(n int64) int64 { return (n+4)&7 - 4 }
	refuted := 0
	for range 20000 {
		var facts []Fact
		var sides [][2]func(env []int64) int64
		var ops []string
		term := func() (Value, func(env []int64) int64) {
			k := r.IntN(3)
			var v Value = VVar{k, string(rune('a' + k))}
			f := func(env []int64) int64 { return env[k] }
			for range r.IntN(4) {
				var w Value
				g := func(env []int64) int64 { return 0 }
				if n := r.Int64N(3) - 1; r.IntN(2) == 0 {
					w, g = VLit{n}, func([]int64) int64 { return n }
				} else {
					k := r.IntN(3)
					w, g = VVar{k, string(rune('a' + k))}, func(env []int64) int64 { return env[k] }
				}
				was := f
				if r.IntN(3) == 0 {
					v, f = prim("-", v, w), func(env []int64) int64 { return wrap(was(env) - g(env)) }
				} else if r.IntN(2) == 0 {
					v, f = prim("+", v, w), func(env []int64) int64 { return wrap(was(env) + g(env)) }
				} else {
					v, f = prim("+", w, v), func(env []int64) int64 { return wrap(was(env) + g(env)) }
				}
			}
			return v, f
		}
		for range 1 + r.IntN(3) {
			x, fx := term()
			y, fy := term()
			op := []string{"==", "==", "<"}[r.IntN(3)]
			facts = append(facts, Fact{prim(op, x, y), r.IntN(2) == 0})
			sides, ops = append(sides, [2]func([]int64) int64{fx, fy}), append(ops, op)
		}
		cases := 5000
		if !refute(3, facts, nil, 3, &cases) {
			continue
		}
		refuted++
		for n := range int64(512) {
			env := []int64{n&7 - 4, n>>3&7 - 4, n>>6&7 - 4}
			all := true
			for i, s := range sides {
				x, y := s[0](env), s[1](env)
				all = all && (ops[i] == "==" && x == y || ops[i] == "<" && x < y) == facts[i].Is
			}
			if all {
				t.Fatalf("refuted facts that can all hold: %v, with %v", facts, env)
			}
		}
	}
	if refuted < 1000 {
		t.Errorf("refuted only %d", refuted)
	}
}
