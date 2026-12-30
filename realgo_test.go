package main

import (
	"cmp"
	"fmt"
	"go/ast"
	goparser "go/parser"
	"go/token"
	"go/types"
	"maps"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
)

// realGo is what the tests below have in common: a journal with a page that it
// writes to, and maybe an older one that is only read.
const realGo = `package p
import ("context"; "errors"; "sync")
var _ sync.WaitGroup
var errFull = errors.New("full")
trusted type context.Context
trusted var context.Canceled error ensures context.Canceled != nil
trusted func (ctx context.Context) Err() error ensures err == nil || err == context.Canceled
trusted pure func errors.Is(err, target error) bool ensures err != target || result
trusted func errors.New(text string) error ensures err != nil
trusted var errFull error ensures errFull != nil && errFull != context.Canceled
pure type Offset int
pure type Note struct { N int; Text []byte }
pure type Page struct { start Offset; notes []Note }
pure type Pair struct { A, B *Page } requires owns(A) && owns(B)
pure type Maybe struct { P *Page } requires P == nil || owns(P)
pure type Journal struct { mu sync.RWMutex; page *Page; old *Page; next Offset } requires owns(page) && (old == nil || owns(old))
	requires next - page.start == len(page.notes) && 0 <= page.start && page.start <= next
checked func NewPage(start Offset) (*Page, error)
	ensures err != nil || owns(result) && result.start == start && len(result.notes) == 0 && 0 <= start
{
	if start < 0 { return nil, errors.New("negative") }
	return &Page{start: start, notes: make([]Note, 0, 8)}, nil
}
checked func (p *Page) Add(n Note) error
	preserves owns(p)
	ensures p.start == old(p.start) && (err == nil || err == errFull)
	ensures err != nil || p.notes == append(old(p.notes), n)
	ensures err == nil || p.notes == old(p.notes)
{
	if len(p.notes) == cap(p.notes) { return errFull }
	p.notes = append(p.notes, n)
	return nil
}
checked func (p *Page) Len() int requires reads(p) ensures result == len(p.notes) { return len(p.notes) }
checked func (j *Journal) add(n Note) error
	preserves owns(j)
	ensures err != nil || j.next == old(j.next) + 1
{
	if j.next + 1 < 0 { return errFull }
	if err := j.page.Add(n); err != nil { return err }
	j.next++
	return nil
}
checked func Fill(xs []int) preserves owns(xs) { for i := range xs { xs[i] = 0 } }
checked func Sum(xs []int) int requires reads(xs) { n := 0; for _, x := range xs { n += x }; return n }
checked func Set(p *Page) preserves owns(p) { p.start = 0 }
checked func Peek(p *Page) Offset requires reads(p) ensures result == p.start { return p.start }
`

func TestRealGo(t *testing.T) {
	for name, src := range map[string]string{
		// Trusted declarations
		"trusted func":      `checked func F(ctx context.Context) error ensures err == nil || err == context.Canceled { return ctx.Err() }`,
		"trusted pure":      `checked func F(err error) bool ensures result || err != errFull { return errors.Is(err, errFull) }`,
		"trusted zero":      `trusted type sync.Once; pure type T struct { O sync.Once }; checked func F() T ensures result.O == (sync.Once{}) { return T{} }`,
		"error text":        `checked func F(err error) string requires err != nil { return "x: " + err.Error() }`,
		"own plain Go func": `trusted func plain(n int) int ensures result == n; func plain(n int) int { return n }; checked func F() ensures true { x := plain(3); assert x == 3 }`,

		// Methods and several results
		"method":              `checked func F(p *Page) int requires reads(p) ensures result == len(p.notes) { return p.Len() }`,
		"method in condition": `checked func F(p *Page) int requires reads(p) ensures 0 <= result { if p.Len() > 0 && p.Len() < 9 { return p.Len() }; return 0 }`,
		"method in a loop":    `checked func F(p *Page) int requires reads(p) ensures 0 <= result && result <= len(p.notes) { i := 0; for i < p.Len() invariant 0 <= i && i <= len(p.notes) decreases len(p.notes) - i { i++ }; return i }`,
		"pure method":         `pure func (n Note) Twice() int { return n.N * 2 }; checked func F(n Note) int ensures result == n.N * 2 { return n.Twice() }`,
		"several results":     `checked func G(n int) (int, int, error) ensures result == n && result2 == n + 1 { return n, n + 1, nil }; checked func F() int ensures result == 4 { _, b, _ := G(3); return b }`,
		"named results":       `checked func G(n int) (a, b int) ensures a == n && b == 2 { a, b = n, 2; return }; checked func F() (int, int) ensures result == 7 { return G(7) }`,
		"reused variable":     `checked func F(p *Page, n Note) error preserves owns(p) { x, err := NewPage(1); if err != nil { return err }; y, err := NewPage(2); if err != nil { return err }; x.start = y.start; return p.Add(n) }`,
		"swap":                `checked func F(a, b int) (int, int) ensures result == b && result2 == a { a, b = b, a; return a, b }`,
		"conversion":          `checked func F(xs []int) Offset ensures result == len(xs) { return Offset(len(xs)) }`,
		"used before":         `checked func F() int ensures result == 2 { return Later() }; checked func Later() int ensures result == 2 { return 2 }`,
		"each other":          `checked func Even(n int) bool { if n == 0 { return true }; return Odd(n - 1) }; checked func Odd(n int) bool { if n == 0 { return false }; return Even(n - 1) }`,

		// Slices
		"copy out":               `checked func F(xs []byte) (out []byte) requires reads(xs) ensures out == xs { d := make([]byte, len(xs)); copy(d, xs); return d }`,
		"copy a part":            `checked func F(xs []byte) (out []byte) requires reads(xs) && 1 <= len(xs) ensures len(out) == 1 && out[0] == xs[0] { d := make([]byte, 1); copy(d, xs); return d }`,
		"write to elements":      `checked func F() int ensures result == 5 { xs := make([]int, 3); xs[1] = 5; xs[2] = 6; return xs[1] }`,
		"write for the caller":   `checked func F(xs []int) requires 0 < len(xs) preserves owns(xs) ensures xs[0] == 1 && len(xs) == old(len(xs)) { xs[0] = 1 }`,
		"lend it":                `checked func F() int { xs := make([]int, 3); Fill(xs); xs[0] = 1; return Sum(xs) + xs[0] }`,
		"grow a variable":        `checked func F(n int) (out []int) ensures n < 0 || len(out) == n { xs := make([]int, 0, 4); for i := 0; i < n; i++ invariant len(xs) == i && (n < 0 || i <= n) { xs = append(xs, i) }; return xs }`,
		"append to a field":      `checked func F(p *Page, n Note) preserves owns(p) ensures len(p.notes) == old(len(p.notes)) + 1 && p.notes[len(p.notes)-1] == n { p.notes = append(p.notes, n) }`,
		"what was there stays":   `checked func F(p *Page, n Note) preserves owns(p) ensures len(p.notes) == old(len(p.notes)) + 1 && (old(len(p.notes)) == 0 || p.notes[0] == old(p.notes[0])) { p.notes = append(p.notes, n) }`,
		"slice literal":          `checked func F() int ensures result == 2 { xs := []int{1, 2}; return xs[1] }`,
		"slice in slice":         `checked func F() int ensures result == 0 { xs := make([]Note, 2); return len(xs[1].Text) }`,
		"write and then give up": `checked func F() (n Note) ensures len(n.Text) == 2 { d := make([]byte, 2); return Note{N: 1, Text: d} }`,

		"nil slice":            `checked func F(p *Page) preserves owns(p) ensures len(p.notes) == 0 { p.notes = nil }`,
		"promise under a lock": `pure type T struct { mu sync.Mutex; A, B int } requires A == B; checked func F(p *T) requires shared(p) { p.mu.Lock(); p.A++; p.B++; p.mu.Unlock() }`,

		// What a struct owns
		"open and close":         `checked func F(q *Pair) preserves owns(q) ensures q.A.start == 1 && q.B.start == 2 { q.A.start = 1; q.B.start = 2 }`,
		"pass a part on":         `checked func F(q *Pair) preserves owns(q) ensures q.B.start == old(q.B.start) { Set(q.A) }`,
		"exchange parts":         `checked func F(q *Pair) preserves owns(q) ensures q.A == old(q.B) && q.A.start == old(q.B.start) { a := q.A; q.A = q.B; q.B = a }`,
		"put in another":         `checked func F(q *Pair) preserves owns(q) { x := &Page{start: 1, notes: make([]Note, 0, 1)}; q.A = x }`,
		"make one":               `checked func F() *Pair ensures owns(result) && result.A.start == 1 { a := &Page{start: 1, notes: make([]Note, 0, 1)}; b := &Page{start: 2, notes: make([]Note, 0, 1)}; return &Pair{A: a, B: b} }`,
		"only read it":           `checked func F(q *Pair) Offset requires reads(q) { return Peek(q.A) + q.B.start }`,
		"read parts are two":     `checked func F(q *Pair) requires reads(q) { assert q.A != q.B }`,
		"maybe there":            `checked func F(m *Maybe) preserves owns(m) { if m.P != nil { m.P.start = 3 } }`,
		"maybe there, reading":   `checked func F(m *Maybe) Offset requires reads(m) { p := m.P; if p != nil { return p.start }; return 0 }`,
		"one of two":             `checked func G(q *Pair, b bool) *Page requires reads(q) ensures result == q.A || result == q.B { if b { return q.A }; return q.B }; checked func F(q *Pair) preserves owns(q) { x := G(q, true); x.start = 4 }`,
		"a loop keeps it":        `checked func F(q *Pair, n int) preserves owns(q) { for i := 0; i < n; i++ { q.A.start = 1; q.B.start = 2 } }`,
		"a loop breaks it once":  `checked func F(j *Journal) preserves owns(j) { for i := 0; i < 3; i++ { j.next = j.next } }`,
		"use it under a lock":    `checked func F(j *Journal, n Note) error requires shared(j) { j.mu.Lock(); defer j.mu.Unlock(); return j.add(n) }`,
		"read it under a lock":   `checked func F(j *Journal) Offset requires shared(j) ensures 0 <= result { j.mu.RLock(); defer j.mu.RUnlock(); return j.page.start }`,
		"share it":               `checked func F() (*Journal, error) ensures err != nil || shared(result) { p, err := NewPage(2); if err != nil { return nil, err }; return &Journal{page: p, next: 2}, nil }`,
		"new page":               `checked func F(j *Journal) error preserves owns(j) { p, err := NewPage(j.next); if err != nil { return err }; j.old = j.page; j.page = p; return nil }`,
		"readers side by side":   `checked func F(j *Journal) requires shared(j) { var wg sync.WaitGroup; wg.Go(func() { j.mu.RLock(); Peek(j.page); j.mu.RUnlock() }); j.mu.RLock(); Peek(j.page); j.mu.RUnlock(); wg.Wait() }`,
		"parts to two routines":  `checked func F(q *Pair) preserves owns(q) ensures q.A.start == 1 && q.B.start == 2 { var wg sync.WaitGroup; wg.Go(func() { q.A.start = 1 }); wg.Go(func() { q.B.start = 2 }); wg.Wait() }`,
		"reading in two at once": `checked func F(j *Journal) requires shared(j) { j.mu.RLock(); var wg sync.WaitGroup; wg.Go(func() { Peek(j.page) }); Peek(j.page); wg.Wait(); j.mu.RUnlock() }`,

		// assert and panic
		"assert":            `checked func F(n int) requires n == 2 { assert n + 1 == 3 }`,
		"unreachable panic": `checked func F(n int) requires 0 <= n { if n < 0 { panic("no") } }`,
	} {
		if err := goCheck(realGo + src); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestRealGoReject(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		// Trusted declarations
		"asked twice":        {`checked func F(ctx context.Context) error ensures err != nil { if ctx.Err() != nil { return ctx.Err() }; return errFull }`, "can't prove"},
		"not trusted":        {`checked func F() { fmt.Appendln(nil, errFull) }`, "undefined: fmt.Appendln"},
		"wrong signature":    {`trusted func errors.Unwrap(err error) int; checked func F() { }`, "errors.Unwrap"},
		"other way around":   {`checked func F(err error) ensures err == errFull { if !errors.Is(err, errFull) { return }; }`, "can't"},
		"error text of nil":  {`checked func F(err error) string { return err.Error() }`, "isn't nil"},
		"trusted body":       {`trusted func g(n int) int { return n }`, "undefined: g"},
		"fields of trusted":  {`trusted type sync.Once; pure type T struct { O sync.Once }; checked func F() T { return T{O: sync.Once{1}} }`, "trusted"},
		"assign to trusted":  {`checked func F() { errFull = nil }`, "errFull"},
		"another answer":     {`trusted func plain() int; func plain() int { return 1 }; checked func F() { x := plain(); y := plain(); assert x == y }`, "can't prove"},
		"proof by a checked": {`checked func G() int ensures result == 1 { for { } }; pure func F() int ensures result == 1 { return G() }`, "checked func"},

		// Methods and several results
		"wrong count":            {`checked func G() (int, int) { return 1, 2 }; checked func F() { a := G() }`, "values"},
		"too few returned":       {`checked func G() (int, int) { return 1 }`, "1"},
		"wrong second result":    {`checked func G(n int) (int, int) ensures result2 == n { return n, 1 }`, "can't prove"},
		"nothing new":            {`checked func F() { a := 1; a := 2 }`, ""},
		"nothing new, a pointer": {`checked func F() { o, err := NewPage(1); if err != nil { return }; o.Add(Note{N: 1}); o, err := NewPage(2) }`, "no new variable"},
		"unknown method":         {`checked func F(p *Page) requires reads(p) { p.Nope() }`, "Nope"},
		"call that writes":       {`checked func G(p *Page) int preserves owns(p) { p.start = 1; return 1 }; checked func F(p *Page) int preserves owns(p) { return G(p) + p.start }`, "line of its own"},
		"method without it":      {`checked func F(p *Page) int { return p.Len() }`, "reads(p)"},
		"writes while reads":     {`checked func F(p *Page, n Note) error requires reads(p) { return p.Add(n) }`, "only read"},

		// Slices: whoever has one relies on it
		"keep what is lent":           {`checked func F(xs []byte) Note requires reads(xs) { return Note{N: 1, Text: xs} }`, "borrowed"},
		"return what is lent":         {`checked func F(xs []byte) []byte requires reads(xs) { return xs }`, "borrowed"},
		"rename what is lent":         {`checked func F(xs []byte) Note requires reads(xs) { ys := xs; return Note{N: 1, Text: ys} }`, "borrowed"},
		"write what is lent":          {`checked func F(xs []int) requires reads(xs) && 0 < len(xs) { xs[0] = 1 }`, "only read"},
		"write what is known":         {`checked func F(xs []int) requires 0 < len(xs) { xs[0] = 1 }`, "others may have it"},
		"write after giving":          {`checked func F() Note { d := make([]byte, 2); n := Note{N: 1, Text: d}; d[0] = d[1]; return n }`, "used as a value"},
		"write after renaming":        {`checked func F() { d := make([]int, 2); e := d; d[0] = 1; assert e[0] == 0 }`, "can't prove this"},
		"write to the new name":       {`checked func F() { d := make([]int, 2); e := d; e[0] = 1; assert d[0] == 0 }`, "can't prove this"},
		"write in the next round":     {`checked func F(p *Page) preserves owns(p) { d := make([]byte, 2); for i := 0; i < 2; i++ { copy(d, p.notes[0].Text); p.notes = append(p.notes, Note{N: 1, Text: d}) } }`, ""},
		"write after a closure":       {`checked func F() int ensures result == 0 { d := make([]int, 2); f := func(i int) int { return d[0] }; d[0] = 5; return f(0) }`, ""},
		"write in a closure":          {`checked func F() int ensures result == 0 { d := make([]int, 2); f := func(i int) int { d[0] = i; return i }; x := f(4); return d[0] }`, ""},
		"write to another's":          {`checked func F(xs, ys []int) requires 0 < len(xs) && 0 < len(ys) preserves owns(xs) ensures len(xs) == 0 || true { xs = ys; xs[0] = 1 }`, ""},
		"write both names":            {`checked func G(xs, ys []int) requires 0 < len(xs) && len(xs) == len(ys) preserves owns(xs) && owns(ys) ensures xs[0] == 1 && ys[0] == 2 { xs[0] = 1; ys[0] = 2 }; checked func F() { d := make([]int, 1); G(d, d) }`, ""},
		"write and read":              {`checked func G(xs, ys []int) requires 0 < len(xs) && len(xs) == len(ys) && reads(ys) preserves owns(xs) ensures ys[0] == old(ys[0]) { xs[0] = 1 }; checked func F() { d := make([]int, 1); G(d, d) }`, ""},
		"write in a routine":          {`checked func F() { d := make([]int, 1); var wg sync.WaitGroup; wg.Go(func() { d[0] = 1 }); wg.Wait() }`, "func literal"},
		"write in a call there":       {`checked func F() { d := make([]int, 1); var wg sync.WaitGroup; wg.Go(func() { Fill(d) }); wg.Go(func() { Fill(d) }); wg.Wait() }`, ""},
		"write next to one":           {`checked func F() { d := make([]int, 1); var wg sync.WaitGroup; wg.Go(func() { x := d[0] }); d[0] = 1; wg.Wait() }`, "can't use it"},
		"write next to a loan":        {`checked func F() { d := make([]int, 1); var wg sync.WaitGroup; wg.Go(func() { x := Sum(d) }); d[0] = 1; wg.Wait() }`, "can't use it"},
		"go Fill":                     {`checked func G(xs []int) requires owns(xs) { }; checked func F() { d := make([]int, 1); go G(d); d[0] = 1 }`, ""},
		"go reads a slice":            {`checked func F() { d := make([]int, 1); go Sum(d); d[0] = 1 }`, "used as a value"},
		"go with a loan":              {`checked func F(xs []int) requires reads(xs) { go Sum(xs) }`, "only borrowed until"},
		"go uses a loan":              {`checked func F(xs []int) requires reads(xs) { go func() { Sum(xs) }() }`, "only borrowed until"},
		"write to a loan next to one": {`checked func F(xs []int) requires 0 < len(xs) preserves owns(xs) { var wg sync.WaitGroup; wg.Go(func() { x := Sum(xs) }); xs[0] = 1; wg.Wait() }`, ""},
		"no wait for a loan":          {`checked func F(xs []int) requires reads(xs) { var wg sync.WaitGroup; wg.Go(func() { x := Sum(xs) }) }`, "Wait for it"},
		"write a loan while ranging":  {`checked func F(xs []int) requires 0 < len(xs) preserves owns(xs) { for _, x := range xs { xs[0] = 7; assert x != 7 } }`, "used as a value"},
		"write while ranging":         {`checked func F() { d := make([]int, 3); for _, x := range d { d[2] = 7; assert x == 0 } }`, "used as a value"},
		"beyond the end":              {`checked func F() { d := make([]int, 3); d[3] = 1 }`, "below the length"},
		"forget the change":           {`checked func F(xs []int) requires 0 < len(xs) preserves owns(xs) ensures xs[0] == old(xs[0]) { xs[0] = 1 }`, "can't prove"},
		"caller sees the change":      {`checked func F() { d := make([]int, 1); Fill(d); assert d[0] == 0 }`, "can't prove"},
		"append for the caller":       {`checked func F(xs []int) preserves owns(xs) { xs = append(xs, 1) }`, "stay the same slice"},
		"append to another":           {`checked func F(xs []int) []int { ys := append(xs, 1); return ys }`, "append only works"},
		"append to a parameter":       {`checked func F(xs []int) []int { xs = append(xs, 1); return xs }`, "others may have it"},
		"append after giving":         {`checked func F() { a := make([]int, 0, 4); b := a; a = append(a, 1) }`, "used as a value"},
		"take it out":                 {`checked func F(p *Page) []Note requires reads(p) { return p.notes }`, "grows with append"},
		"take it out in a copy":       {`checked func F(p *Page) Page requires reads(p) { return *p }`, "would copy a Page"},
		"start with another's":        {`checked func F(xs []Note) *Page ensures owns(result) { return &Page{start: 0, notes: xs} }`, "slice of its own"},
		"assign another's":            {`checked func F(p *Page, xs []Note) preserves owns(p) { p.notes = xs }`, ""},
		"negative make":               {`checked func F(n int) { d := make([]int, n) }`, "isn't negative"},
		"small capacity":              {`checked func F(n int) requires 0 <= n { d := make([]int, n, 2) }`, "capacity"},
		"rely on cap":                 {`checked func F() { d := make([]int, 0, 4); assert cap(d) == 0 }`, ""},
		"element of a slice":          {`checked func F() { d := make([][]int, 2); d[0][1] = 3 }`, ""},
		"field of an element":         {`checked func F() { d := make([]Note, 2); d[0].N = 3; assert d[0].N == 0 }`, ""},

		"a call in a loop":       {`checked func Put(xs []int) requires 0 < len(xs) preserves owns(xs) ensures xs[0] == 3 { xs[0] = 3 }; checked func F() int ensures result == 0 { d := make([]int, 2); for i := 0; i < 2; i++ { Put(d) }; return d[0] }`, "can't prove"},
		"a call and a closure":   {`checked func F() int ensures result == 0 { d := make([]int, 2); f := func(i int) int { return d[0] }; Fill(d); return f(0) }`, "can't prove"},
		"a reused variable":      {`checked func G() (int, int) ensures result == 1 && result2 == 5 { return 1, 5 }; checked func F() int ensures result == 5 { a := 1; f := func(i int) int { return a }; b, a := G(); a, c := G(); return f(b + c) }`, "can't prove"},
		"nil or empty":           {`checked func F(xs []int) requires xs == nil { }`, "use len instead"},
		"half a promise":         {`pure type T struct { mu sync.Mutex; A, B int } requires A == B; checked func F(p *T) requires shared(p) { p.mu.Lock(); p.A++; p.mu.Unlock() }`, "T requires, before this unlocks it"},
		"share a broken promise": {`pure type T struct { mu sync.Mutex; A, B int } requires A == B; checked func F() *T ensures shared(result) { return &T{A: 1} }`, "T requires"},

		// What a struct owns
		"same part twice":       {`checked func F() *Pair ensures owns(result) { a := &Page{start: 1, notes: make([]Note, 0, 1)}; return &Pair{A: a, B: a} }`, "can't"},
		"lend the same twice":   {`checked func G(q *Pair) requires reads(q) { assert q.A != q.B }; checked func F() { a := &Page{start: 1, notes: make([]Note, 0, 1)}; q := &Pair{A: a, B: a}; G(q) }`, "own the same memory twice"},
		"give a part away":      {`checked func G(p *Page) requires owns(p) { }; checked func F(q *Pair) preserves owns(q) { G(q.A) }`, "owns(q.A)"},
		"lose a part":           {`checked func F(q *Pair, p *Page) preserves owns(q) { q.A = p }`, "owns(p)"},
		"keep a part":           {`checked func F(q *Pair) *Page preserves owns(q) ensures owns(result) { return q.A }`, "can't"},
		"use after giving":      {`checked func G(q *Pair) requires owns(q) { }; checked func F(q *Pair) requires owns(q) { a := q.A; G(q); a.start = 1 }`, "a"},
		"maybe nil":             {`checked func F(m *Maybe) preserves owns(m) { m.P.start = 3 }`, "only there if"},
		"break the promise":     {`checked func F(j *Journal) preserves owns(j) { j.next++ }`, "Journal requires"},
		"break it in a part":    {`checked func F(j *Journal, n Note) preserves owns(j) { err := j.page.Add(n) }`, "Journal requires"},
		"break it under a lock": {`checked func F(j *Journal) requires shared(j) { j.mu.Lock(); j.next++; j.mu.Unlock() }`, "Journal requires"},
		"break it in a loop":    {`checked func F(j *Journal, n int) preserves owns(j) { for i := 0; i < n; i++ { j.next = 0 } }`, "Journal requires"},
		"one or the other":      {`checked func G(q *Pair, b bool) *Page requires reads(q) ensures result == q.A || result == q.B { if b { return q.A }; return q.B }; checked func F(q *Pair) preserves owns(q) ensures q.A.start == 4 { x := G(q, true); x.start = 4 }`, "can't prove"},
		"part to a routine":     {`checked func F(q *Pair) preserves owns(q) { var wg sync.WaitGroup; wg.Go(func() { q.A.start = 1 }); q.A.start = 2; wg.Wait() }`, "possible race"},
		"whole and part":        {`checked func G(q *Pair) preserves owns(q) { }; checked func F(q *Pair) preserves owns(q) { var wg sync.WaitGroup; wg.Go(func() { q.A.start = 1 }); G(q); wg.Wait() }`, ""},
		"part after unlock":     {`checked func F(j *Journal) requires shared(j) { j.mu.Lock(); p := j.page; j.mu.Unlock(); p.start = 1 }`, "p"},
		"part after runlock":    {`checked func F(j *Journal) Offset requires shared(j) { j.mu.RLock(); p := j.page; j.mu.RUnlock(); return p.start }`, "p"},
		"write under rlock":     {`checked func F(j *Journal) requires shared(j) { j.mu.RLock(); j.page.start = 1; j.mu.RUnlock() }`, "with RLock"},
		"write it under rlock":  {`checked func F(j *Journal) requires shared(j) { j.mu.RLock(); j.next = 1; j.mu.RUnlock() }`, "with RLock"},
		"runlock while read":    {`checked func F(j *Journal) requires shared(j) { j.mu.RLock(); var wg sync.WaitGroup; wg.Go(func() { Peek(j.page) }); j.mu.RUnlock(); wg.Wait() }`, "race"},
		"wrong unlock":          {`checked func F(j *Journal) requires shared(j) { j.mu.RLock(); j.mu.Unlock() }`, "wrong way"},
		"wrong runlock":         {`checked func F(j *Journal) requires shared(j) { j.mu.Lock(); j.mu.RUnlock() }`, "wrong way"},
		"share and keep a part": {`checked func F(p *Page) *Journal requires owns(p) && p.start == 0 && len(p.notes) == 0 ensures shared(result) { j := &Journal{page: p, next: 0}; G(j); p.start = 1; return j }; checked func G(j *Journal) requires shared(j) { }`, ""},
		"share a broken one":    {`checked func F(p *Page) *Journal requires owns(p) && p.start == 0 && len(p.notes) == 0 ensures shared(result) { return &Journal{page: p, next: 5} }`, "Journal requires"},
		"nil page":              {`checked func F() *Journal ensures shared(result) { return &Journal{next: 0} }`, "nil"},

		// assert and panic
		"wrong assert":    {`checked func F(n int) { assert n == 2 }`, "can't prove"},
		"reachable panic": {`checked func F(n int) { if n < 0 { panic("no") } }`, "panic"},
	} {
		err := goCheck(realGo + c.src)
		if err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: wrong error: %v", name, err)
		} else {
			t.Logf("refused %s: %v", name, err)
		}
	}
}

const randomGo = `package main
import ("errors"; "fmt")
trusted func errors.New(text string) error ensures err != nil
pure type Note struct { N int; T []int }
pure type Box struct { N int; L []int }
pure type Two struct { A, B *Box; K int } requires owns(A) && owns(B)
pure type May struct { P *Box } requires P == nil || owns(P)
checked func Fill(xs []int, n int) preserves owns(xs) requires 0 < len(xs) ensures xs[0] == n { xs[0] = n }
checked func Sum(xs []int) int requires reads(xs) && len(xs) == 2 ensures result == xs[0] + xs[1] { return xs[0] + xs[1] }
checked func (b *Box) Push(n int) (int, error) preserves owns(b)
	ensures b.L == append(old(b.L), n) && b.N == old(b.N) && result == len(b.L) && err == nil { b.L = append(b.L, n); return len(b.L), nil }
checked func (t *Two) Swap() preserves owns(t) ensures t.A == old(t.B) && t.B == old(t.A) && t.K == old(t.K)
	ensures t.A.N == old(t.B.N) && t.B.N == old(t.A.N) && t.A.L == old(t.B.L) && t.B.L == old(t.A.L) { a := t.A; t.A = t.B; t.B = a }
checked func (t *Two) Pick(first bool) *Box requires reads(t) ensures first && result == t.A || !first && result == t.B { if first { return t.A }; return t.B }
checked func NewBox(n int) (*Box, error) ensures err != nil || owns(result) && result.N == n && len(result.L) == 0 ensures (err == nil) == (n != 3) { if n == 3 { return nil, errors.New("three") }; return &Box{N: n, L: make([]int, 0, 1)}, nil }
`

// randomPrograms says how to write programs at random.
type randomPrograms struct {
	header string   // what they all have
	start  string   // how each begins
	used   string   // names the variables, because Go wants all of them to be used
	look   []string // what to look at in the end: ints
	stmt   func(r *rand.Rand, none string) string
	steps  int     // how many statements to try, or 0 for 20
	least  float64 // how much of the values it has to prove, or 0 for half
}

// each calls f with 0 up to n, on a few threads.
func each(n int, f func(i int)) {
	var wg sync.WaitGroup
	for part := range 4 {
		wg.Go(func() {
			for i := part; i < n; i += 4 {
				f(i)
			}
		})
	}
	wg.Wait()
}

// run writes programs and runs them. The checker must never prove something else than
// what happens.
func (p randomPrograms) run(t *testing.T, programs int) {
	seed := 0
	if s := os.Getenv("PROGRAMS"); s != "" {
		fmt.Sscan(s, &programs)
		fmt.Sscan(os.Getenv("SEED"), &seed)
	}
	look := p.look
	bodies, ends := make([]string, programs), make([]string, programs)
	results := "(" + strings.Repeat("int, ", len(look)-1) + "int) "
	check := func(body, end, ensures string) error {
		src := []byte(p.header + "checked func F() " + results + ensures + " { " + body + "return " + end + " }")
		if dir := os.Getenv("LAST"); dir != "" { // for a crash of the checker: the file is what it was at
			f, err := os.CreateTemp(dir, "*.cube")
			if err != nil {
				t.Fatal(err)
			}
			f.Write(src)
			f.Close()
			defer func() {
				if r := recover(); r != nil {
					panic(fmt.Sprint(f.Name(), ": ", r))
				}
				os.Remove(f.Name())
			}()
		}
		_, _, err := process("t.cube", src)
		return err
	}
	none := strings.Repeat("0, ", len(look)-1) + "0"
	each(programs, func(i int) {
		r := rand.New(rand.NewPCG(uint64(i+seed), 9))
		// Keep what the checker accepts.
		body := p.start
		for range cmp.Or(p.steps, 20) {
			if next := body + p.stmt(r, none) + "; "; check(next, none, "") == nil {
				body = next
			}
		}
		end := make([]string, len(look))
		for k, x := range look {
			end[k] = "0"
			if check(body, x+strings.Repeat(", 0", len(look)-1), "") == nil {
				end[k] = x
			}
		}
		bodies[i], ends[i] = body, strings.Join(end, ", ")
	})

	head := strings.TrimSpace(p.header) + "\n"
	run := ""
	_, out, err := process("t.cube", []byte(head))
	if err != nil {
		t.Fatal(err)
	}
	for i, b := range bodies { // one at a time, because what one does to a field can be a problem for others
		_, one, err := process("t.cube", []byte(head+fmt.Sprintf("checked func F%d() %s{ %sreturn %s }\n", i, results, b, ends[i])))
		if err != nil {
			t.Fatal(err)
		}
		at := strings.Index(string(one), fmt.Sprintf("func F%d(", i))
		out = append(append(out, '\n'), one[at:]...)
		run += fmt.Sprintf("fmt.Println(F%d()); ", i)
	}
	out = append(out, "func main() { "+run+" }"...)
	// Go wants every variable to be used, and the checker doesn't.
	blanks := strings.Repeat("_, ", strings.Count(p.used, ",")) + "_"
	text := useAll(t, strings.ReplaceAll(string(out), p.start, p.start+blanks+" = "+p.used+"; "))
	file := filepath.Join(t.TempDir(), "main.go")
	if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
	printed, err := exec.Command("go", "run", file).CombinedOutput()
	if err != nil {
		os.WriteFile(filepath.Join(os.TempDir(), "gocube-random.go"), []byte(text), 0o644)
		t.Fatalf("%v\n%s", err, printed)
	}
	lines := strings.Split(string(printed), "\n")
	var proved, asked atomic.Int64
	each(programs, func(i int) {
		for k, n := range strings.Fields(lines[i]) {
			if strings.Split(ends[i], ", ")[k] == "0" {
				continue
			}
			name := "result"
			if k > 0 {
				name = fmt.Sprintf("result%d", k+1)
			}
			asked.Add(1)
			if err := check(bodies[i], ends[i], "ensures "+name+" == "+n); err == nil {
				proved.Add(1)
			} else {
				t.Logf("didn't prove that %s is %s: %v\n%s", look[k], n, err, bodies[i])
			}
			if check(bodies[i], ends[i], "ensures "+name+" != "+n) == nil {
				t.Errorf("%s is %s, and the checker proved that it isn't:\n%s", look[k], n, bodies[i])
			}
		}
	})
	t.Logf("proved %d of %d values", proved.Load(), asked.Load())
	if float64(proved.Load()) < float64(asked.Load())*cmp.Or(p.least, 0.5) {
		t.Errorf("only proved %d of %d values", proved.Load(), asked.Load())
	}
}

// useAll adds _ = x after each x := ... that isn't used.
func useAll(t *testing.T, src string) string {
	fset := token.NewFileSet()
	f, err := goparser.ParseFile(fset, "main.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	unused := map[token.Pos]string{}
	note := func(err error) {
		if e, ok := err.(types.Error); ok {
			if name, ok := strings.CutPrefix(e.Msg, "declared and not used: "); ok {
				unused[e.Pos] = name
			}
		}
	}
	(&types.Config{Importer: goLibrary, Error: note}).Check("main", fset, []*ast.File{f}, nil)
	add := map[int]string{}
	ast.Inspect(f, func(n ast.Node) bool {
		if s, ok := n.(*ast.AssignStmt); ok {
			for _, x := range s.Lhs {
				if name := unused[x.Pos()]; name != "" {
					add[fset.Position(s.End()).Offset] += "; _ = " + name
				}
			}
		}
		return true
	})
	for _, at := range slices.Backward(slices.Sorted(maps.Keys(add))) {
		src = src[:at] + add[at] + src[at:]
	}
	return src
}

// TestRealGoRandom writes programs with slices, pointers and structs that own them.
func TestRealGoRandom(t *testing.T) {
	const start = "a := 1; b := 2; xs := make([]int, 2); ys := []int{4, 5}; p := &Box{N: 6, L: make([]int, 0, 4)}; q := &Box{N: 7, L: make([]int, 1, 4)}; " +
		"c := &Box{N: 8, L: make([]int, 1)}; d := &Box{N: 9, L: make([]int, 0, 1)}; t := &Two{A: c, B: d, K: 1}; n := Note{N: 3, T: []int{1, 2}}; m := &May{}; "
	look := []string{"a", "b", "len(xs)", "len(ys)", "n.N", "n.T[0]", "xs[1]", "ys[0]", "p.N", "len(p.L)", "q.N", "len(q.L)", "t.A.N", "len(t.A.L)", "t.B.N", "len(t.B.L)", "t.K", "p.L[0]", "q.L[0]", "t.A.L[0]", "t.B.L[0]"}
	randomPrograms{randomGo, start, "a, b, xs, ys, p, q, t, n, m", look, func(r *rand.Rand, none string) string {
		pick := func(list ...string) string { return list[r.IntN(len(list))] }
		box := func() string { return pick("p", "q", "p", "q", "t.A", "t.B", "m.P", "o", "c") }
		var expr func() string
		expr = func() string {
			k := pick("0", "1", "0", "len(xs)-1", "a")
			switch r.IntN(12) {
			case 0, 1:
				return pick("0", "1", "2", "3", "7")
			case 2, 3:
				return pick("a", "b", "t.K", "n.N")
			case 4, 5:
				return pick("xs", "ys", "xs", "ys", "n.T") + "[" + k + "]"
			case 6, 7:
				return box() + ".N"
			case 8:
				return box() + ".L[" + k + "]"
			case 9:
				return "len(" + pick("xs", "ys", box()+".L") + ")"
			case 10:
				return "Sum(" + pick("xs", "ys", "n.T", box()+".L") + ")"
			}
			return expr() + pick(" + ", " - ") + expr()
		}
		var stmt func(depth int) string
		stmt = func(depth int) string {
			s := pick("xs", "ys")
			switch r.IntN(23) {
			case 0, 1:
				return pick("a", "b", "n.N", "t.K") + " = " + expr()
			case 2, 3:
				return s + "[" + pick("0", "1", "a", "len("+s+")-1") + "] = " + expr()
			case 4, 5:
				return s + " = append(" + s + ", " + expr() + ")"
			case 6:
				return "copy(" + s + ", " + pick("xs", "ys", "n.T", box()+".L") + ")"
			case 7:
				return s + " = " + pick("xs", "ys", "n.T", "make([]int, 2)", "[]int{a, b}")
			case 8:
				return "n.T = " + s
			case 9:
				return "n = Note{N: " + expr() + ", T: " + s + "}"
			case 10, 11:
				return box() + ".N = " + expr()
			case 12:
				x := box()
				return x + ".L = append(" + x + ".L, " + expr() + ")"
			case 13, 14:
				return pick("p", "q", "t.A", "t.B", "m.P") + " = " + box()
			case 15:
				return "Fill(" + s + ", " + expr() + ")"
			case 16:
				return pick("_, _", "a, _", "b, _") + " = " + box() + ".Push(" + expr() + ")"
			case 17:
				return "t.Swap()"
			case 18:
				return "o := t.Pick(" + expr() + " < " + expr() + "); o.N = " + expr()
			case 19:
				return "o, err := NewBox(" + expr() + "); if err != nil { return " + none + " }; " + pick("p", "t.A", "m.P", "q") + " = o"
			case 20:
				return "p, q = q, p"
			}
			if depth == 0 {
				return "a++"
			}
			if r.IntN(3) == 0 {
				return "for i := 0; i < 2; i++ { " + stmt(depth-1) + "; " + stmt(depth-1) + " }"
			}
			if r.IntN(4) == 0 {
				return "switch y := " + expr() + "; y { " + pick("", "default: "+stmt(depth-1)+"; ") + "case 0: " + stmt(depth-1) + "; case 1, 2: " + stmt(depth-1) + " }"
			}
			return "if " + expr() + " < " + expr() + pick("", " && "+expr()+" != "+expr()) + " { " + stmt(depth-1) + " } else { " + stmt(depth-1) + " }"
		}
		return stmt(2)
	}, 0, 0}.run(t, 24)
}

// TestPartsRandom starts goroutines that use the parts of a struct. A program is fine
// if two that run at the same time only share what neither writes.
func TestPartsRandom(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 4))
	fine := 0
	const programs = 800
	for range programs {
		type use struct{ read, write [4]bool } // of q, its two parts, and p
		body := func() (string, use) {
			var u use
			out := ""
			for range 1 + r.IntN(2) {
				i := r.IntN(3)
				x := []string{"q.A", "q.B", "p"}[i]
				u.read[0] = u.read[0] || i < 2
				switch r.IntN(6) {
				case 0:
					out += x + ".start = 1; "
					u.write[i+1] = true
				case 1:
					out += "Set(" + x + "); "
					u.write[i+1] = true
				case 2, 3:
					out += "Peek(" + x + "); "
					u.read[i+1] = true
				case 4:
					out += "if " + x + ".start > 1 { Peek(" + x + ") }; "
					u.read[i+1] = true
				case 5:
					if r.IntN(3) > 0 {
						out += "Whole(q); "
						u.read[1], u.read[2] = true, true
					} else {
						out += "Reset(q); "
						u.write = [4]bool{true, true, true, u.write[3]}
					}
					u.read[0] = true
				}
			}
			return out, u
		}
		clash := func(a, b use) bool {
			for i := range a.read {
				if a.write[i] && (b.read[i] || b.write[i]) || b.write[i] && a.read[i] {
					return true
				}
			}
			return false
		}
		good := true
		var running []use
		src := "var g sync.WaitGroup; "
		for range 2 + r.IntN(3) {
			text, u := body()
			for _, o := range running {
				good = good && !clash(o, u)
			}
			if r.IntN(2) == 0 {
				src += "g.Go(func() { " + text + "}); "
				running = append(running, u)
			} else {
				src += text
			}
			if r.IntN(4) == 0 {
				src += "g.Wait(); "
				running = nil
			}
		}
		_, _, err := process("t.cube", []byte(`package p
import "sync"
pure type Page struct { start int }
pure type Pair struct { A, B *Page } requires owns(A) && owns(B)
checked func Set(p *Page) preserves owns(p) { p.start = 0 }
checked func Peek(p *Page) int requires reads(p) ensures result == p.start { return p.start }
checked func Whole(q *Pair) requires reads(q) { Peek(q.A); Peek(q.B) }
checked func Reset(q *Pair) preserves owns(q) { q.A.start = 0; q.B.start = 0 }
checked func F(p *Page, q *Pair) preserves owns(p) && owns(q) { `+src+"g.Wait() }"))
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
