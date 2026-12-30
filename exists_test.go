package main

import (
	"os"
	"strings"
	"testing"
)

const three = `data Kind { None(); Some(n int); Other() }
pure func big(k Kind) bool { switch k { case None(): return false; case Some(n): return n > 5; case Other(): return true } }
pure func ok(k Kind) bool { switch k { case None(): return true; case Some(n): return n > 3; case Other(): return true } }
pure type Exists[P func(n int) any] struct { N int; Is P(N) }
proof Three() Exists[func(n int) any { return n == 3 }] { return Exists[func(n int) any { return n == 3 }]{N: 3, Is: Stay(3)} }
`

// TestExists is about pairs that a proof makes, and about ByLogic.
func TestExists(t *testing.T) {
	for name, src := range map[string]string{
		"take it apart":      `proof F() Path(int, Three().N, 3) { return Three().Is }`,
		"hand it on":         `proof F(x Exists[func(n int) any { return n == 3 }]) Exists[func(n int) any { return n == 3 }] { return Exists[func(n int) any { return n == 3 }]{N: x.N, Is: x.Is} }`,
		"by logic":           `proof F(m, n int, h Path(bool, m < n, true), k Path(bool, n < 7, true)) Path(bool, m < 7, true) { return ByLogic(m < 7, h, k) }`,
		"from a false one":   `proof F(m, n int, h Path(bool, m < n, false)) Path(bool, n <= m, true) { return ByLogic(n <= m, h) }`,
		"the case is known":  `proof F(k Kind, h big(k) == true) ok(k) == true { switch k { case None(): return ByLogic(ok(None())); case Some(n): return ByLogic(n > 3, h); case Other(): return ByLogic(ok(Other())) } }`,
		"requires in a case": `pure func F(k Kind, z int) int requires big(k) { switch k { case None(): return 1 / z; case Some(n): return 10 / n; case Other(): return 1 } }`,
	} {
		if err := goCheck(prelude + three + src); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}

func TestExistsReject(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		"wrong witness":        {`proof F() Exists[func(n int) any { return n == 3 }] { return Exists[func(n int) any { return n == 3 }]{N: 4, Is: Stay(4)} }`, "type mismatch"},
		"no proof":             {`proof F() Exists[func(n int) any { return n == 3 }] { return Exists[func(n int) any { return n == 3 }]{N: 3} }`, "Exists has no field Is"},
		"unknown field":        {`proof F() Exists[func(n int) any { return n == 3 }] { return Exists[func(n int) any { return n == 3 }]{N: 3, Is: Stay(3), M: 1} }`, "no field M"},
		"field twice":          {`proof F() Exists[func(n int) any { return n == 3 }] { return Exists[func(n int) any { return n == 3 }]{N: 3, N: 4, Is: Stay(3)} }`, "twice"},
		"without names":        {`proof F() Exists[func(n int) any { return n == 3 }] { return Exists[func(n int) any { return n == 3 }]{3, Stay(3)} }`, "names of the fields"},
		"another claim":        {`proof F(x Exists[func(n int) any { return n == 3 }]) Path(int, x.N, 4) { return x.Is }`, "mismatch"},
		"when it runs":         {`pure func F() int { return Three().N }`, "proofs are erased"},
		"made when it runs":    {`pure func F() int { return Exists[func(n int) any { return n == 3 }]{N: 3, Is: 3}.N }`, ""},
		"in data":              {`data Box { Put(x Exists[func(n int) any { return n == 3 }]) }`, ""},
		"not small":            {`proof P[A any](x A) A { return x }; proof F() Exists[func(n int) any { return n == 3 }] { return P[Exists[func(n int) any { return n == 3 }]](Three()) }`, "any1"},
		"logic from nothing":   {`proof F(b bool) b == true { return ByLogic(b) }`, "by logic"},
		"logic backwards":      {`proof F(m, n int, h Path(bool, m <= n, true)) Path(bool, m < n, true) { return ByLogic(m < n, h) }`, "by logic"},
		"logic of false":       {`proof F(b bool, h b == false) b == true { return ByLogic(b, h) }`, "by logic"},
		"logic that wraps":     {`proof F(n int) Path(bool, n < n + 1, true) { return ByLogic(n < n + 1) }`, "by logic"},
		"logic from an int":    {`proof F(n int, h n == 3) Path(bool, n > 2, true) { return ByLogic(n > 2, h) }`, "needs a proof that something is true"},
		"logic from two bools": {`proof F(b, c bool, h b == c) b == true { return ByLogic(b, h) }`, "== true or == false"},
		"logic when it runs":   {`pure func F(b bool) bool { return ByLogic(true)(0) }`, "pure func"},
		"wrong case":           {`proof F(k Kind, h big(k) == true) ok(k) == true { switch k { case None(): return ByLogic(ok(None())); case Some(n): return ByLogic(n > 6, h); case Other(): return ByLogic(ok(Other())) } }`, "by logic"},
		"another variable":     {`proof F(j, k Kind, h big(j) == true) ok(k) == true { switch k { case None(): return ByLogic(ok(None())); case Some(n): return ByLogic(n > 3, h); case Other(): return ByLogic(ok(Other())) } }`, "by logic"},
		"after the switch":     {`pure func F(j, k Kind) int requires big(k) { switch j { case None(): return 1; case Some(n): return 10 / n; case Other(): return 1 } }`, "divisor"},
		"path in a data type":  {`data Bag { Empty(); Add(x int, r Bag); Swap(x, y int, r Bag) Path(Bag, Add(x, Add(y, r)), Add(y, Add(x, r))) }; proof F(b Bag, c bool, h c == true) c == false { switch b { case Empty(): return ByLogic(c, h); case Add(x, r): return ByLogic(c, h); case Swap(x, y, r)(i): return ByLogic(c, h) } }`, "mismatch"},
	} {
		err := goCheck(prelude + three + c.src)
		if err == nil {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		} else {
			t.Logf("%s: %v", name, err)
		}
	}
}

// TestModelMistakes breaks the proofs of lesson 29 in one place each.
func TestModelMistakes(t *testing.T) {
	src, err := os.ReadFile("examples/lesson29.cube")
	if err != nil {
		t.Fatal(err)
	}
	for name, c := range map[string]struct{ old, new, want string }{
		"scales up only":       {"seen.Replicas == seen.Wanted {", "seen.Replicas >= seen.Wanted {", "what is ensured"},
		"deletes first":        {"return a.Send(Update(seen.Version, seen.Wanted))", "a.Send(Delete())\n\treturn a.Send(Create(seen.Wanted))", "API.Send requires"},
		"always one":           {"Create(seen.Wanted)", "Create(1)", ""},
		"ignores an error":     {"if err != nil {\n\t\treturn err", "if err != nil {\n\t\treturn a.Send(Delete())", "API.Send requires"},
		"server ignores it":    {"There: true, Replicas: n, Version: s.Version + 1}\n\tcase Delete", "There: true, Replicas: s.Replicas, Version: s.Version + 1}\n\tcase Delete", "what is ensured"},
		"no first good run":    {"gets(t, good), wait)", "stays(t, good), wait)", "mismatch"},
		"wrong time":           {"gets(t, good), wait)", "gets(t, good), t)", "mismatch"},
		"careless writes":      {"held, now)", "now)", "by logic"},
		"others go on":         {"matches(s2), calm)", "matches(s2), now)", "by logic"},
		"calm only at first":   {"does(t), calm(t), now)", "does(t), calm(Start()), now)", "mismatch"},
		"forgets the start":    {"From: Later(s.From, from),", "From: from,", "mismatch"},
		"any run is good":      {"case Nothing():\n\t\treturn ByLogic(matches(s), good)", "case Nothing():\n\t\treturn ByLogic(matches(s), held)", "by logic"},
		"claims it from start": {"From:  Next(t),", "From:  Start(),", "mismatch"},
	} {
		s := string(src)
		if strings.Count(s, c.old) != 1 {
			t.Errorf("%s: %q is there %d times", name, c.old, strings.Count(s, c.old))
			continue
		}
		_, _, err := process("lesson29.cube", []byte(strings.Replace(s, c.old, c.new, 1)))
		if err == nil {
			t.Errorf("%s: accepted", name)
		} else if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		}
	}
}
