package main

import (
	"math/rand/v2"
	"strings"
	"testing"
)

const mapsGo = `package p
import ("errors"; "fmt"; "sync")
var _ sync.WaitGroup
trusted func errors.New(text string) error ensures err != nil
trusted func fmt.Errorf(format string, args ...any) error ensures err != nil
pure type At struct { X, Y int }
pure type Small struct { N int } requires 0 < N
pure type Stock struct { mu sync.RWMutex; items map[string]int } requires items != nil && every(items, func(name string, n int) bool { return 0 <= n })
pure type Box struct { m map[int]int; n int }
pure type Fixed struct { M map[string]int }
pure type Pair struct { A, B *Box } requires owns(A) && owns(B)
checked func Set(m map[int]int, k, v int) requires m != nil preserves owns(m) ensures m == put(old(m), k, v) { m[k] = v }
checked func Look(m map[int]int, k int) (int, bool) requires reads(m) ensures result == m[k] { v, ok := m[k]; return v, ok }
checked func (b *Box) Put(k, v int) preserves owns(b) requires b.m != nil ensures b.m == put(old(b.m), k, v) && b.n == old(b.n) { b.m[k] = v }
`

func TestMaps(t *testing.T) {
	for name, src := range map[string]string{
		"old at a key":     `checked func F(m map[string]int, k string) preserves owns(m) requires m != nil ensures m[k] == old(m)[k] + 1 { m[k]++ }`,
		"lend to ...any":   `checked func F(k []byte, b *Box) error requires reads(k) && reads(b) { return fmt.Errorf("%s %v", k, b) }`,
		"put at a key":     `checked func F(m map[int]int, k, j int) requires k != j ensures put(m, k, 1)[j] == m[j] && delete(m, k)[j] == m[j] { }`,
		"same but for k":   `checked func F(m, n map[int]int, k, j int) requires delete(m, k) == delete(n, k) && j != k ensures m[j] == n[j] { }`,
		"there and back":   `checked func F(m map[int]int, k int) preserves owns(m) requires m != nil && every(m, func(i, v int) bool { return v != 0 }) ensures m == old(m) { v := m[k]; m[k] = 1; if v == 0 { delete(m, k) } else { m[k] = v } }`,
		"delete twice":     `checked func F(m map[int]int, k int) ensures delete(delete(m, k), k) == delete(m, k) { }`,
		"either order":     `checked func F(m map[int]int, i, j int) requires i != j ensures put(put(m, i, 1), j, 2) == put(put(m, j, 2), i, 1) { }`,
		"put back":         `checked func F(m map[int]int, k int) requires m != nil && m[k] == 3 ensures m == put(m, k, 3) { }`,
		"look up":          `checked func F() int ensures result == 2 { m := map[string]int{"a": 1, "b": 2}; return m["b"] }`,
		"absent":           `checked func F() int ensures result == 0 { m := map[string]int{"a": 1}; return m["c"] }`,
		"write":            `checked func F(k string) int ensures result == 5 { m := make(map[string]int); m[k] = 5; return m[k] }`,
		"others stay":      `checked func F(a, b string) int requires a != b ensures result == 1 { m := map[string]int{a: 1}; m[b] = 2; return m[a] }`,
		"comma ok":         `checked func F(m map[string]int, k string) int ensures result == m[k] || result == -1 { if v, ok := m[k]; ok { return v }; return -1 }`,
		"only ok":          `checked func F() bool ensures result { m := map[int]bool{3: false}; _, ok := m[3]; return ok }`,
		"reuse ok":         `checked func F(m map[int]int) int ensures result == m[1] + m[2] { a, ok := m[1]; b, ok := m[2]; if !ok { return a }; return a + b }`,
		"assign two":       `checked func F(m map[int]int) int ensures result == m[1] { a, ok := 1, false; a, ok = m[1]; if ok { return a }; return 0 }`,
		"length":           `checked func F(m map[int]int, k int) int ensures result <= 2 && 1 <= result { n := make(map[int]int); n[k] = 1; n[3] = 1; return len(n) }`,
		"length after":     `checked func F(k int) { m := map[int]int{1: 1}; m[1] = 2; assert len(m) == 1; m[2] = 2; assert len(m) == 2; delete(m, 1); assert len(m) == 1; delete(m, 1); assert len(m) == 1 }`,
		"delete":           `checked func F(k int) { m := map[int]int{1: 1, 2: 5}; delete(m, 1); _, ok := m[1]; assert !ok; assert m[1] == 0 && m[2] == 5 }`,
		"count":            `checked func F(m map[string]int, k string) preserves owns(m) requires m != nil ensures m[k] == old(m[k]) + 1 { m[k]++ }`,
		"nil map":          `checked func F() { var m map[string]int; assert m == nil && len(m) == 0; delete(m, "a"); if m != nil { panic("no") } }`,
		"nil or not":       `checked func F(m map[string]int) int { if m == nil { return 0 }; return len(m) }`,
		"struct key":       `checked func F() { m := map[At]int{At{1, 2}: 3}; m[At{X: 2, Y: 1}] = 4; assert m[At{1, 2}] == 3 }`,
		"bool key":         `checked func F(b bool) { m := map[bool]int{true: 1, false: 2}; assert !b || m[b] == 1; assert b || m[b] == 2 }`,
		"pointer key":      `checked func F(p, q *Box) requires p != q { m := map[*Box]int{p: 1, q: 2}; assert m[p] == 1 }`,
		"named types":      `pure type Name string; checked func F(n Name) { m := map[Name]int{}; m[n] = 1; assert m[n] == 1 }`,
		"bytes as key":     `checked func F(m map[string]int, k []byte) int requires reads(k) ensures result == m[string(k)] { return m[string(k)] }`,
		"slices in it":     `checked func F() int ensures result == 7 { m := map[string][]int{"a": []int{7}}; xs := m["a"]; return xs[0] }`,
		"small":            `checked func F(m map[int]Small, k int) int ensures 0 <= result { if _, ok := m[k]; ok { return m[k].N }; return 0 }`,
		"same key":         `checked func F(m map[int]int, a, b int) requires a == b { assert m[a] == m[b] }`,
		"equal strings":    `checked func F(m map[string]int, a, b string) requires a == b { assert m[a] == m[b]; if _, ok := m[a]; ok { x, ok := m[b]; assert ok && x == m[a] } }`,
		"pure":             `pure func F(m map[string]int, k string) int ensures result == m[k] { v, ok := m[k]; if ok { return v }; return 0 }`,
		"pure and builds":  `pure func F(n int) map[int]int requires 0 <= n ensures n == 0 || result[0] == 1 { m := map[int]int{}; for i := 0; i < n; i++ invariant 0 <= i && m != nil && (i == 0 || m[0] == 1) { m[i] = i + 1 }; return m }`,
		"lend it":          `checked func F() { m := make(map[int]int); Set(m, 1, 2); m[2] = 3; Set(m, 4, 4); assert m[1] == 2 && m[2] == 3; x, ok := Look(m, 2); assert x == 3 }`,
		"make with a size": `checked func F(n int) { m := make(map[int]int, n); m[1] = 1 }`,
		"any key":          `checked func F(m map[int]int, k int) requires every(m, func(k, v int) bool { return v < 10 }) { if v, ok := m[k]; ok { assert v < 10 } }`,
		"prove any":        `checked func F(m map[int]int, k int) preserves owns(m) requires m != nil && every(m, func(k, v int) bool { return v < 10 }) ensures every(m, func(k, v int) bool { return v < 10 }) { m[k] = 3 }`,
		"any after delete": `checked func F(m map[int]int, k int) preserves owns(m) preserves every(m, func(k, v int) bool { return v < 10 }) { delete(m, k) }`,
		"any is weaker":    `checked func F(m map[int]int) requires every(m, func(k, v int) bool { return v < 10 }) { assert every(m, func(j, w int) bool { return w < 11 }) }`,
		"any key of nil":   `checked func F() { assert every(map[int]int{}, func(k, v int) bool { return false }) }`,
		"about the key":    `checked func F() { m := map[int]int{}; for i := 0; i < 9; i++ invariant m != nil && every(m, func(k, v int) bool { return k < i && v == k + 1 }) { m[i] = i + 1 }; if v, ok := m[4]; ok { assert v == 5 } }`,
		"any of a slice":   `checked func F(xs []int, i int) requires every(xs, func(i, x int) bool { return 0 <= x }) && 0 <= i && i < len(xs) ensures 0 <= xs[i] { }`,
		"fill a slice":     `checked func F(n int) (out []int) requires 0 <= n ensures len(out) == n && every(out, func(i, x int) bool { return x == i }) { xs := make([]int, n); for i := range xs invariant every(xs, func(j, x int) bool { return j >= i || x == j }) { xs[i] = i }; return xs }`,
		"numbered":         `checked func F(names []string) (m map[string]int) ensures every(m, func(k string, n int) bool { return 0 <= n && n < len(m) }) { ids := make(map[string]int); for _, name := range names invariant ids != nil && every(ids, func(k string, n int) bool { return 0 <= n && n < len(ids) }) { if _, ok := ids[name]; !ok { ids[name] = len(ids) } }; return ids }`,

		// In a field
		"write to a field":     `checked func F(b *Box) preserves owns(b) requires b.m != nil ensures b.m[1] == 2 { b.m[1] = 2 }`,
		"method":               `checked func F(b *Box) preserves owns(b) requires b.m != nil { b.Put(1, 2); b.Put(3, 4); assert b.m[1] == 2 && b.m[3] == 4 }`,
		"delete from a field":  `checked func F(b *Box) preserves owns(b) ensures len(b.m) <= old(len(b.m)) { delete(b.m, 1) }`,
		"count in a field":     `checked func F(b *Box) preserves owns(b) requires b.m != nil && b.n == 1 { b.m[b.n] += b.n; assert b.m[1] == old(b.m[1]) + 1 }`,
		"start with one":       `checked func F() *Box ensures owns(result) && result.m != nil { return &Box{m: make(map[int]int)} }`,
		"fill and hand over":   `checked func F() *Box ensures owns(result) && result.m[1] == 5 { m := map[int]int{}; m[1] = 5; return &Box{m: m} }`,
		"in a loop":            `checked func F(b *Box, n int) preserves owns(b) requires b.m != nil { for i := 0; i < n; i++ invariant b.m != nil { b.m[i] = i } }`,
		"in a struct variable": `checked func F() { b := Box{m: map[int]int{}}; b.m[1] = 2; assert b.m[1] == 2 }`,
		"two boxes":            `checked func F(q *Pair) preserves owns(q) requires q.A.m != nil ensures q.B.m == old(q.B.m) { q.A.m[1] = 2 }`,
		"lend a field":         `checked func F(b *Box) requires reads(b) { x, ok := Look(b.m, 1); assert x == b.m[1] }`,
		"empty it":             `checked func F(b *Box) preserves owns(b) ensures len(b.m) == 0 { b.m = make(map[int]int) }`,
		"share a constant one": `checked func F(m map[string]int) (Fixed, Fixed) ensures result.M["a"] == result2.M["a"] { return Fixed{M: m}, Fixed{M: m} }`,
		"under a lock":         `checked func (s *Stock) Add(name string, n int) error requires shared(s) { s.mu.Lock(); defer s.mu.Unlock(); if n < 0 { return errors.New("no") }; if s.items[name] + n < 0 { return fmt.Errorf("too many of %s: %d", name, n) }; s.items[name] += n; return nil }`,
		"take":                 `checked func (s *Stock) Take(name string, n int) error requires shared(s) && 0 <= n { s.mu.Lock(); defer s.mu.Unlock(); if s.items[name] < n { return fmt.Errorf("not enough") }; if s.items[name] == n { delete(s.items, name); return nil }; s.items[name] -= n; return nil }`,
		"new one":              `checked func F() *Stock ensures shared(result) { return &Stock{items: map[string]int{}} }`,
		"read lock":            `checked func (s *Stock) Has(name string) int requires shared(s) ensures 0 <= result { s.mu.RLock(); defer s.mu.RUnlock(); return s.items[name] }`,

		// Going through one
		"range":                `checked func F(m map[string]int) bool requires every(m, func(k string, v int) bool { return 0 < v }) { for k, v := range m { assert 0 < v && m[k] == v }; return true }`,
		"range over keys":      `checked func F(m map[string]int) []string { out := make([]string, 0); for k := range m { out = append(out, k) }; return out }`,
		"range for nothing":    `checked func F(m map[string]int) int ensures 0 <= result { n := 0; for range m invariant 0 <= n { if n < 100 { n++ } }; return n }`,
		"write while ranging":  `checked func F() { m := map[int]int{1: 1}; for k := range m invariant m != nil { m[k] = 0 }; for k, v := range m invariant m != nil { m[k] = v } }`,
		"delete while ranging": `checked func F(b *Box) preserves owns(b) { for k, v := range b.m { if v == 0 { delete(b.m, k) } } }`,
		"range and stop":       `checked func F(m map[string]int) string { for k, v := range m { if v == 3 { return k }; if v == 4 { break }; continue }; return "" }`,

		// Numbers
		"uint":              `checked func F(n, m uint) requires n < m { assert n + 1 <= m; assert 0 <= n && n != m; assert n < 5 || n >= 5 }`,
		"uint as index":     `checked func F(xs []int, i uint) int requires i < uint(len(xs)) { return xs[i] }`,
		"uint goes round":   `checked func F(n uint) requires n == 0 { assert n - 1 > 5 }`,
		"uint and int":      `checked func F(n uint) requires n < 100 { assert int(n) < 100 && 0 <= int(n); x := int(n) - 100; assert x < 0; assert uint(x) > 5 }`,
		"make with a uint":  `checked func F(n uint) []int requires n < 100 ensures uint(len(result)) == n { return make([]int, n) }`,
		"rest of a uint":    `checked func F(h, n uint) uint requires n != 0 && n < 1000 ensures result < n { return h % n }`,
		"rest of an int":    `checked func F(h, n int) int requires 0 < n ensures 0 <= result && result < n { r := h % n; if r < 0 { return -r }; return r }`,
		"int32":             `checked func F(h uint32, n uint) uint requires 0 < n && n <= 2147483647 ensures result < n { r := int32(h) % int32(n); if r < 0 { r = -r }; return uint(r) }`,
		"int32 goes round":  `checked func F(x int32) requires x == 2147483647 { assert x + 1 < 0 }`,
		"uint8":             `checked func F(x uint8) { assert x <= 255; y := uint8(int(x) + 1); assert x == 255 || y == x + 1; assert x != 255 || y == 0 }`,
		"half":              `checked func F(a, b int) int requires 0 <= a && a <= b ensures a <= result && result <= b { return a + (b - a) / 2 }`,
		"count down a uint": `pure func F(n uint) uint { for n > 0 { n-- }; return n }`,
		"minus":             `checked func F(x int) int requires 0 < x ensures result < 0 { return -x }`,

		"slice or nil":    `checked func F(xs []int) int { if xs == nil { assert len(xs) == 0; return 0 }; return len(xs) }`,
		"other arguments": `checked func F(k []byte, n int, err error) error ensures err2 != nil || true { return fmt.Errorf("%s %d %w", string(k), n, err) }`,
	} {
		src = strings.ReplaceAll(src, "ensures err2 != nil || true ", "")
		if err := goCheck(mapsGo + src); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestMapsReject(t *testing.T) {
	const wg = "var wg sync.WaitGroup; "
	for name, c := range map[string]struct{ src, want string }{
		"nil map":              {`checked func F() { var m map[string]int; m["a"] = 1 }`, "isn't nil"},
		"maybe nil":            {`checked func F(m map[string]int) preserves owns(m) { m["a"] = 1 }`, "isn't nil"},
		"nil in a field":       {`checked func F() { b := &Box{}; b.m[1] = 1 }`, "isn't nil"},
		"still there":          {`checked func F() { m := map[int]int{1: 1}; delete(m, 1); assert m[1] == 1 }`, "can't prove"},
		"key could be equal":   {`checked func F(a, b string) int ensures result == 1 { m := map[string]int{a: 1}; m[b] = 2; return m[a] }`, "can't prove"},
		"key may be absent":    {`checked func F(m map[string]int) { _, ok := m["a"]; assert ok }`, "can't prove"},
		"zero or absent":       {`checked func F(m map[string]int) requires m["a"] == 0 { _, ok := m["a"]; assert !ok }`, "can't prove"},
		"wrong length":         {`checked func F(m map[int]int) preserves owns(m) requires m != nil ensures len(m) == old(len(m)) + 1 { m[1] = 1 }`, "can't prove"},
		"length of literal":    {`checked func F(a, b int) { m := map[int]int{a: 1, b: 2}; assert len(m) == 2 }`, "can't prove"},
		"no zero":              {`checked func F(m map[int]Small, k int) int ensures 0 < result { return m[k].N }`, "no zero value"},
		"no zero, two":         {`checked func F(m map[int]Small, k int) int ensures 0 < result { v, ok := m[k]; if ok { return 1 }; return v.N }`, "no zero value"},
		"wrong key type":       {`checked func F(m map[string]int) int { return m[1] }`, "type mismatch"},
		"wrong value type":     {`checked func F() { m := map[string]int{}; m["a"] = "b" }`, "type mismatch"},
		"slice as key":         {`checked func F(m map[[]int]int) { }`, "can't be the type of a key"},
		"error as key":         {`checked func F(m map[error]int) { }`, "can't be the type of a key"},
		"unknown key":          {`checked func F[K any](m map[K]int) { }`, "can't be the type of a key"},
		"compare maps":         {`checked func F(m, n map[int]int) bool { return m == n }`, "compares"},
		"every in code":        {`checked func F(m map[int]int) bool { return every(m, func(k, v int) bool { return true }) }`, "only for contracts"},
		"put in code":          {`checked func F(m map[int]int) { n := put(m, 1, 1) }`, "undefined"},
		"every, wrong":         {`checked func F(m map[int]int) preserves owns(m) requires m != nil && every(m, func(k, v int) bool { return v < 10 }) ensures every(m, func(k, v int) bool { return v < 10 }) { m[1] = 10 }`, "can't prove"},
		"every, stronger":      {`checked func F(m map[int]int) requires every(m, func(k, v int) bool { return v < 10 }) { assert every(m, func(k, v int) bool { return v < 9 }) }`, "can't prove"},
		"every, but absent":    {`checked func F(m map[int]int) requires every(m, func(k, v int) bool { return 0 < v }) { assert 0 < m[1] }`, "can't prove"},
		"every, wrong index":   {`checked func F(xs []int, i int) requires every(xs, func(i, x int) bool { return 0 <= x }) { assert 0 <= xs[i] }`, ""},
		"every, wrong types":   {`checked func F(m map[string]int) requires every(m, func(k int, v int) bool { return true }) { }`, "type mismatch"},
		"every index inside":   {`checked func F(xs, ys []int) requires every(xs, func(i, x int) bool { return ys[i] == x }) { }`, "below the length"},
		"not every":            {`checked func F(m map[int]int) { assert !every(m, func(k, v int) bool { return v == 0 }) }`, "can't prove"},
		"numbered by position": {`checked func F(names []string) (m map[string]int) ensures every(m, func(k string, n int) bool { return 0 <= n && n < len(m) }) { ids := make(map[string]int); for i, name := range names invariant ids != nil && every(ids, func(k string, n int) bool { return 0 <= n && n < len(ids) }) { ids[name] = i }; return ids }`, "keeps this invariant"},

		// Who has it
		"write to another's":     {`checked func F(m map[int]int) requires m != nil { m[1] = 1 }`, "others may have it"},
		"delete from another's":  {`checked func F(m map[int]int) { delete(m, 1) }`, "others may have it"},
		"write what is lent":     {`checked func F(m map[int]int) requires reads(m) && m != nil { m[1] = 1 }`, "only read"},
		"keep what is lent":      {`checked func F(m map[string]int) Fixed requires reads(m) { return Fixed{M: m} }`, "borrowed"},
		"another name":           {`checked func F() { m := map[int]int{}; n := m; m[1] = 1; assert n[1] == 0 }`, "used as a value"},
		"write to another name":  {`checked func F() { m := map[int]int{}; n := m; n[1] = 1; assert m[1] == 0 }`, "others may have it"},
		"write after giving":     {`checked func F() Fixed { m := map[string]int{}; x := Fixed{M: m}; m["a"] = 1; return x }`, "used as a value"},
		"delete after giving":    {`checked func F() Fixed { m := map[string]int{}; x := Fixed{M: m}; delete(m, "a"); return x }`, "used as a value"},
		"hand over and keep":     {`checked func F() int { m := map[int]int{}; b := &Box{m: m}; b.m[1] = 2; return m[1] }`, "one of its own"},
		"hand over twice":        {`checked func F() { m := map[int]int{}; a := &Box{m: m}; b := &Box{m: m}; a.m = b.m }`, "one of its own"},
		"hand over in a loop":    {`checked func F() { m := map[int]int{}; for i := 0; i < 2; i++ { b := &Box{m: m}; b.Put(1, i) } }`, "one of its own"},
		"hand over a loan":       {`checked func F(m map[int]int) *Box { return &Box{m: m} }`, "one of its own"},
		"assign a loan":          {`checked func F(b *Box, m map[int]int) preserves owns(b) { b.m = m }`, "one of its own"},
		"hand over and range":    {`checked func F() { m := map[int]int{1: 1}; for k := range m { b := &Box{m: m}; b.Put(k, 2) } }`, "one of its own"},
		"zero stays":             {`checked func F(m map[int]int, k int) preserves owns(m) requires m != nil ensures m == old(m) { v := m[k]; m[k] = 1; if v == 0 { delete(m, k) } else { m[k] = v } }`, "can't prove"},
		"same but for k":         {`checked func F(m, n map[int]int, k, j int) requires delete(m, k) == delete(n, k) ensures m[j] == n[j] { }`, "can't prove"},
		"delete from nil":        {`checked func F(m map[int]int, k int) ensures delete(put(m, k, 1), k) == delete(m, k) { }`, "can't prove"},
		"either order":           {`checked func F(m map[int]int, i, j int) ensures put(put(m, i, 1), j, 2) == put(put(m, j, 2), i, 1) { }`, "can't prove"},
		"alike at one key":       {`checked func F(m, n map[int]int, k int) requires m != nil && n != nil && m[k] == n[k] && len(m) == len(n) ensures m == n { }`, "can't prove"},
		"0 isn't absent":         {`checked func F(m map[int]int, k int) requires m != nil && m[k] == 0 ensures m == put(m, k, 0) { }`, "can't prove"},
		"hand over a result":     {`checked func F() (m map[int]int, b *Box) ensures owns(b) { m = map[int]int{}; b = &Box{m: m}; return }`, "one of its own"},
		"struct in a closure":    {`checked func F() int ensures result == 0 { b := Box{m: map[int]int{}}; f := func(i int) int { return b.m[i] }; b.m[1] = 5; return f(1) }`, "can't prove"},
		"delete and a closure":   {`checked func F() int ensures result == 1 { b := Box{m: map[int]int{1: 1}}; f := func(i int) int { return b.m[i] }; delete(b.m, 1); return f(1) }`, "can't prove"},
		"swap names":             {`checked func F() { m, n := map[int]int{}, map[int]int{}; x := n; m, n = n, m; m[1] = 1; assert x[1] == 0 }`, "others may have it"},
		"a slice and a struct":   {`checked func F() (xs []int) { xs = make([]int, 1); y := xs; xs[0] = 1; assert y[0] == 0; return }`, "can't prove this"},
		"wrong trusted type":     {`trusted type sync.Mutex int`, "convert"},
		"take it out":            {`checked func F(b *Box) map[int]int requires reads(b) { return b.m }`, "can't be taken out"},
		"copy the struct":        {`checked func F(b *Box) Box requires reads(b) { return *b }`, "would copy a Box"},
		"copy a variable":        {`checked func F() { b := Box{m: map[int]int{}}; c := b; b.m[1] = 2; assert c.m[1] == 0 }`, "would copy a Box"},
		"move between":           {`checked func F(q *Pair) preserves owns(q) { q.A.m = q.B.m }`, "one of its own"},
		"lend twice":             {`checked func G(m, n map[int]int) requires m != nil && reads(n) preserves owns(m) ensures n[1] == old(n[1]) { m[1] = 7 }; checked func F() { m := map[int]int{}; G(m, m) }`, "can't get it twice"},
		"lend a part and all":    {`checked func G(b *Box, m map[int]int) preserves owns(b) requires b.m != nil && reads(m) ensures m[1] == old(m[1]) { b.m[1] = 7 }; checked func F(b *Box) preserves owns(b) requires b.m != nil { G(b, b.m) }`, "could be this map"},
		"no permission":          {`checked func F(b *Box) requires b.m != nil { b.m[1] = 1 }`, ""},
		"only to read":           {`checked func F(b *Box) requires reads(b) && b.m != nil { b.m[1] = 1 }`, "only read"},
		"without the lock":       {`checked func F(s *Stock) requires shared(s) { s.items["a"] = 1 }`, "possible race"},
		"read without the lock":  {`checked func F(s *Stock) int requires shared(s) { return s.items["a"] }`, "possible race"},
		"write with a read lock": {`checked func F(s *Stock) requires shared(s) { s.mu.RLock(); s.items["a"] = 1; s.mu.RUnlock() }`, "with RLock"},
		"delete with read lock":  {`checked func F(s *Stock) requires shared(s) { s.mu.RLock(); delete(s.items, "a"); s.mu.RUnlock() }`, "with RLock"},
		"break the promise":      {`checked func F(s *Stock, n int) requires shared(s) { s.mu.Lock(); s.items["a"] = n; s.mu.Unlock() }`, "Stock requires"},
		"new without a map":      {`checked func F() *Stock ensures shared(result) { return &Stock{} }`, "Stock requires"},
		"in a routine":           {`checked func F() { m := map[int]int{}; ` + wg + `wg.Go(func() { m[1] = 1 }); wg.Wait() }`, "func literal"},
		"next to a routine":      {`checked func F() { m := map[int]int{}; ` + wg + `wg.Go(func() { x := m[1] }); m[1] = 1; wg.Wait() }`, "can't use it"},
		"lent to a routine":      {`checked func F() { m := map[int]int{}; go Set(m, 1, 1); x := m[1] }`, "can't own a slice or a map"},
		"read by a routine":      {`checked func F() { m := map[int]int{}; go Look(m, 1); m[1] = 1 }`, "used as a value"},
		"field in a routine":     {`checked func F(b *Box) preserves owns(b) requires b.m != nil { ` + wg + `wg.Go(func() { b.m[1] = 1 }); x := b.m[2]; wg.Wait() }`, "possible race"},
		"field read by one":      {`checked func F(b *Box) preserves owns(b) requires b.m != nil { ` + wg + `wg.Go(func() { Look(b.m, 1) }); b.m[2] = 1; wg.Wait() }`, "possible race"},
		"in a closure":           {`checked func F() int ensures result == 0 { m := map[int]int{}; f := func(i int) int { return m[i] }; m[1] = 5; return f(1) }`, "can't prove"},
		"closure and a call":     {`checked func F() int ensures result == 0 { m := map[int]int{}; f := func(i int) int { return m[i] }; Set(m, 1, 5); return f(1) }`, "can't prove"},
		"a call in a loop":       {`checked func F() int ensures result == 0 { m := map[int]int{}; for i := 0; i < 2; i++ invariant m != nil { Set(m, 1, 5) }; return m[1] }`, "can't prove"},
		"a delete in a loop":     {`checked func F() int ensures result == 1 { m := map[int]int{1: 1}; for i := 0; i < 2; i++ { delete(m, 1) }; return m[1] }`, "can't prove"},
		"a field in a loop":      {`checked func F(b *Box) int preserves owns(b) requires b.m != nil && b.m[1] == 0 ensures result == 0 { for i := 0; i < 2; i++ invariant b.m != nil { b.m[i] = 5 }; return b.m[1] }`, "can't prove"},
		"struct in a loop":       {`checked func F() int ensures result == 0 { b := Box{m: map[int]int{}}; for i := 0; i < 2; i++ invariant b.m != nil { b.m[i] = 5 }; return b.m[1] }`, "can't prove"},
		"a map in a map":         {`checked func F() { m := map[int]map[int]int{}; m[1] = map[int]int{}; m[1][2] = 3 }`, ""},
		"append to an element":   {`checked func F() { m := map[int][]int{}; m[1] = append(m[1], 2) }`, "append only works"},
		"field of an element":    {`checked func F() { m := map[int]At{}; m[1].X = 2 }`, ""},
		"index moves":            {`checked func G(b *Box) int preserves owns(b) ensures b.n == 2 && result == 7 && b.m == old(b.m) { b.n = 2; return 7 }; checked func F(b *Box) preserves owns(b) requires b.m != nil { b.m[b.n] = G(b) }`, "line of its own"},
		"slice index moves":      {`checked func G(b *Box) int preserves owns(b) ensures b.n == 1 && result == 7 { b.n = 1; return 7 }; checked func F(b *Box) preserves owns(b) requires b.n == 0 { xs := make([]int, 2); xs[b.n] = G(b) }`, "line of its own"},
		"pass on a part":         {`checked func F(b *Box) preserves owns(b) requires b.m != nil { Set(b.m, 1, 1) }`, "has to be a variable"},

		// Going through one
		"pure range":           {`pure func F(m map[int]int) int { for k := range m { return k }; return 0 }`, "another order"},
		"all were seen":        {`checked func F(m map[int]int) int ensures result == len(m) { n := 0; for range m { n++ }; return n }`, "can't prove"},
		"a round happens":      {`checked func F(m map[int]int) bool ensures result { for range m { return true }; return false }`, "can't prove"},
		"never ends?":          {`checked func F(m map[int]int) requires len(m) == 0 { for range m { }; assert false }`, "can't prove"},
		"key is still there":   {`checked func F(b *Box) preserves owns(b) { for k := range b.m { delete(b.m, k); _, ok := b.m[k]; assert ok } }`, "can't prove"},
		"another map":          {`checked func F() { m := map[int]int{1: 1}; for k := range m { m = map[int]int{}; m[k] = 1 } }`, "another map"},
		"another map in field": {`checked func F(b *Box) preserves owns(b) { for k := range b.m { b.m = map[int]int{}; x := k } }`, "another map"},
		"another box":          {`checked func F(q *Pair) preserves owns(q) { p := q.A; for k := range p.m { p = q.B; assert p.m[k] == p.m[k] } }`, "another map"},
		"range without a lock": {`checked func F(s *Stock) requires shared(s) { for range s.items { } }`, "possible race"},
		"unlock while ranging": {`checked func F(s *Stock) requires shared(s) { s.mu.RLock(); for range s.items { s.mu.RUnlock() } }`, ""},
		"copies by ranging":    {`checked func F(m map[int]Box) { for _, b := range m { x := b.n } }`, "would copy a Box"},
		"copies with two":      {`checked func F(m map[int]Box) { b, ok := m[1] }`, "would copy a Box"},
		"value is old":         {`checked func F() { m := map[int]int{1: 1}; for k, v := range m invariant m != nil { m[k] = 5; assert m[k] == v } }`, "can't prove"},

		// Numbers
		"uint below zero":    {`checked func F(n uint) uint ensures result < n { return n - 1 }`, "can't prove"},
		"uint of an int":     {`checked func F(n int) requires n < 5 { assert uint(n) < 5 }`, "can't prove"},
		"int of a uint":      {`checked func F(n uint) { assert 0 <= int(n) }`, "can't prove"},
		"uint as an index":   {`checked func F(xs []int, n uint) int requires int(n) < len(xs) { return xs[n] }`, "isn't negative"},
		"make uint":          {`checked func F(n uint) []int { return make([]int, n) }`, "isn't negative"},
		"mixed":              {`checked func F(n uint, m int) bool { return n < m }`, "type mismatch"},
		"negative uint":      {`checked func F() { n := uint(1); n = -1 }`, "doesn't fit"},
		"big uint8":          {`checked func F() uint8 { return uint8(256) }`, "doesn't fit"},
		"int32 cut":          {`checked func F(n uint) int32 ensures uint(result) == n { return int32(n) }`, "can't prove"},
		"int32 sum":          {`checked func F(n int32) int32 ensures n < result { return n + 1 }`, "can't prove"},
		"int32 divisor":      {`checked func F(h int32, n uint) int32 requires 0 < n { return h % int32(n) }`, "divisor"},
		"rest keeps sign":    {`checked func F(h, n int) int requires 0 < n ensures 0 <= result { return h % n }`, "can't prove"},
		"smallest int":       {`checked func F(x int) int ensures 0 <= result { if x < 0 { return -x }; return x }`, "can't prove"},
		"uint8 sum":          {`checked func F(x, y uint8) uint8 ensures x <= result { return x + y }`, "can't prove"},
		"uint32 as int":      {`checked func F(h uint32) int ensures 0 <= result { return int(h) }`, "can't prove"},
		"int64 to int32":     {`checked func F(n int64) int32 ensures int64(result) == n { return int32(n) }`, "can't prove"},
		"half of a negative": {`checked func F(a int) int ensures result <= a { return a / 2 }`, "can't prove"},

		// nil, and ...any
		"empty isn't nil":   {`checked func F(xs []int) requires len(xs) == 0 { if xs != nil { panic("no") } }`, "panic"},
		"nobody lent it":    {`checked func F(b *Box) error { return fmt.Errorf("%v", b) }`, "could look at what this points to"},
		"pointer to ...any": {`checked func F(b *Box) error { return fmt.Errorf("%v", b) }`, "points to"},
		"no format":         {`checked func F() error { return fmt.Errorf() }`, "argument"},
		"pure ...any":       {`trusted pure func fmt.Sprintf(format string, args ...any) string`, "a pure func"},
	} {
		err := goCheck(mapsGo + c.src)
		if err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: wrong error: %v", name, err)
		} else {
			t.Logf("refused %s: %v", name, err)
		}
	}
}

const mapsRandomGo = `package main
import "fmt"
pure type Box struct { N int; M map[int]int }
pure type Fix struct { F map[int]int }
pure type Two struct { A, B *Box } requires owns(A) && owns(B)
trusted func below(m map[int]int, n int) bool requires reads(m) ensures result == every(m, func(k, v int) bool { return v < n })
trusted func self(m map[int]int, n int) bool requires reads(m) ensures result == every(m, func(k, v int) bool { return k == v || n < k })
func below(m map[int]int, n int) bool { for _, v := range m { if v >= n { return false } }; return true }
func self(m map[int]int, n int) bool { for k, v := range m { if k != v && n >= k { return false } }; return true }
checked func Set(m map[int]int, k, v int) requires m != nil preserves owns(m) ensures m == put(old(m), k, v) { m[k] = v }
checked func Look(m map[int]int, k int) (int, bool) requires reads(m) ensures result == m[k] && (result2 || result == 0) { v, ok := m[k]; return v, ok }
checked func (b *Box) Put(k, v int) preserves owns(b) requires b.M != nil ensures b.M == put(old(b.M), k, v) && b.N == old(b.N) { b.M[k] = v }
checked func (b *Box) Drop(k int) preserves owns(b) ensures b.M == delete(old(b.M), k) && b.N == old(b.N) { delete(b.M, k) }
checked func (t *Two) Swap() preserves owns(t) ensures t.A == old(t.B) && t.B == old(t.A) && t.A.M == old(t.B.M) && t.B.M == old(t.A.M) { a := t.A; t.A = t.B; t.B = a }
checked func (t *Two) Pick(first bool) *Box requires reads(t) ensures first && result == t.A || !first && result == t.B { if first { return t.A }; return t.B }
`

// TestMapsRandom writes programs with maps, and with numbers of several types.
func TestMapsRandom(t *testing.T) {
	const start = "a := 1; b := 2; m := map[int]int{1: 3}; n := make(map[int]int); s := map[string]int{\"a\": 1}; " +
		"p := &Box{N: 6, M: map[int]int{0: 1}}; q := &Box{N: 7, M: make(map[int]int)}; c := &Box{N: 8}; d := &Box{N: 9, M: map[int]int{2: 2}}; t := &Two{A: c, B: d}; " +
		"x := Fix{F: map[int]int{1: 1, 2: 4}}; u := uint(3); i := int32(5); w := uint8(200); h := uint32(7); "
	look := []string{"a", "b", "len(m)", "m[0]", "m[1]", "m[2]", "len(n)", "n[0]", "n[1]", "len(s)", `s["a"]`, `s["b"]`, "p.N", "len(p.M)", "p.M[0]", "p.M[1]", "len(q.M)", "q.M[1]",
		"len(t.A.M)", "t.A.M[1]", "t.B.M[2]", "x.F[1]", "len(x.F)", "int(u)", "int(i)", "int(w)", "int(h)"}
	randomPrograms{mapsRandomGo, start, "a, b, m, n, s, p, q, t, x, u, i, w, h, fmt.Sprint()", look, func(r *rand.Rand, none string) string {
		pick := func(list ...string) string { return list[r.IntN(len(list))] }
		box := func() string { return pick("p", "q", "t.A", "t.B", "o", "p") }
		some := func() string { return pick("m", "n", "m", "n", box()+".M", "x.F") }
		// The programs end up in one package. So none of them may write to F, or give M another
		// map, because then the others couldn't use them freely.
		own := func() string { return pick("m", "n", box()+".M") }
		text := func() string { return pick(`"a"`, `"b"`, `"c"`) }
		key := func() string { return pick("0", "1", "2", "1", "a", "b", "k", "len(m)") }
		var expr func() string
		expr = func() string {
			switch r.IntN(13) {
			case 0, 1:
				return pick("0", "1", "2", "3", "-1", "7")
			case 2, 3:
				return pick("a", "b", "v", "k")
			case 4, 5, 6:
				return some() + "[" + key() + "]"
			case 7:
				return "s[" + text() + "]"
			case 8:
				return "len(" + pick("s", some()) + ")"
			case 9:
				return box() + ".N"
			case 10, 11:
				return "int(" + pick("u", "i", "w", "h") + ")"
			}
			return expr() + pick(" + ", " - ", " % ", " / ") + pick(expr(), "3")
		}
		number := func(x string) string { // of the type of x
			to := map[string]string{"u": "uint", "i": "int32", "w": "uint8", "h": "uint32"}[x]
			return pick("1", "2", "100", x, to+"("+expr()+")", to+"("+pick("u", "i", "w", "h")+")")
		}
		cond := func() string {
			switch r.IntN(6) {
			case 0:
				x := pick("u", "i", "w", "h")
				return x + pick(" < ", " <= ", " == ", " > ") + number(x)
			case 1:
				return "below(" + some() + ", " + expr() + ")"
			case 2:
				return "self(" + some() + ", " + expr() + ")"
			case 3:
				return some() + pick(" == ", " != ") + "nil"
			}
			return expr() + pick(" < ", " == ", " != ") + expr()
		}
		var stmt func(depth int) string
		stmt = func(depth int) string {
			switch r.IntN(26) {
			case 0, 1:
				return pick("a", "b", box()+".N") + " = " + expr()
			case 2, 3, 4, 5:
				return own() + "[" + key() + "]" + pick(" = ", " += ") + expr()
			case 6, 7:
				return "delete(" + own() + ", " + key() + ")"
			case 8:
				return "s[" + text() + "] = " + expr()
			case 9:
				return "delete(s, " + text() + ")"
			case 10:
				return pick("m", "n") + " = " + pick("make(map[int]int)", "map[int]int{1: a, b: 2}", "nil", "m", "x.F")
			case 11:
				return "x = Fix{F: " + pick("m", "n", "x.F", "map[int]int{a: 1, 2: b}") + "}"
			case 12:
				return pick("p", "q", "t.A", "t.B") + " = " + box()
			case 13:
				return "Set(" + pick("m", "n") + ", " + key() + ", " + expr() + ")"
			case 14:
				return "a, ok := Look(" + some() + ", " + key() + "); if ok { b = a }"
			case 15:
				return box() + ".Put(" + key() + ", " + expr() + ")"
			case 16:
				return box() + ".Drop(" + key() + ")"
			case 17:
				return "o := t.Pick(" + cond() + "); o.M[" + key() + "] = " + expr()
			case 18:
				return "if v, ok := " + some() + "[" + key() + "]; ok { b = v; " + stmt(0) + " } else { " + stmt(0) + " }"
			case 19:
				return "o := &Box{N: 1, M: " + pick("m", "n", "map[int]int{3: 1}") + "}; " + pick("p", "q", "t.A") + " = o"
			case 20, 21:
				x := pick("u", "i", "w", "h")
				return x + " = " + number(x) + pick(" + ", " - ", " * ", " / ", " % ") + number(x)
			}
			if r.IntN(12) == 0 {
				return "t.Swap()"
			}
			if depth == 0 {
				return "a++"
			}
			switch r.IntN(6) {
			case 0:
				return "for i := 0; i < 2; i++ { " + stmt(depth-1) + "; " + stmt(depth-1) + " }"
			case 1:
				return "for k, v := range " + some() + " { s[\"c\"] = k - v; " + stmt(depth-1) + pick("", "; break", "; "+stmt(depth-1)) + " }"
			case 2:
				return "switch y := " + expr() + "; y { " + pick("", "default: "+stmt(depth-1)+"; ") + "case 0: " + stmt(depth-1) + "; case 1, 2: " + stmt(depth-1) + " }"
			}
			return "if " + cond() + " { " + stmt(depth-1) + " } else { " + stmt(depth-1) + " }"
		}
		return stmt(2)
	}, 0, 0}.run(t, 12)
}
