package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

const sharedCube = `package shared

import "example.com/m/deep"

data Clock {
	Zero()
	Tick(before Clock)
}

data Maybe[A any] {
	Nothing()
	Just(x A)
}

pure func Later(wait, from Clock) Clock {
	switch wait {
	case Zero():
		return from
	case Tick(w):
		return Tick(Later(w, from))
	}
}

pure func Small(n int) bool { return n < limit }

pure func Same[F[_] any, A any](x F[A]) F[A] { return x }

pure func hidden(n int) int { return n }

const limit = 10

pure func Twice(n int) int
	ensures result == n + n
{
	return n + hidden(n)
}

checked func Add(n int) int
	requires 0 <= n && n < 100
	ensures result == n + 1
{
	return n + 1
}

pure type Pair struct {
	Later  int
	Second int
} requires Later <= Second

// A method may have the name of a func.
pure func (p Pair) Twice() Pair { return Pair{Later: p.Later, Second: p.Second} }

pure func Less(a, b int) bool { return a < b }

proof LessThan(a, b, c int, first Less(a, b) == true, second Less(b, c) == true) Less(a, c) == true { return ByLogic(Less(a, c), first, second) }

// Both has a proof about any Good, where Good is also a name of this package.
pure type Law[S any] struct {
	Good func(s S) bool
	Next func(s S) S
	Keep proof(s S) deep.Implies(Good(s), Good(Next(s))) == true
}

pure func Good(n int) bool { return n > 0 }

proof Always[S any](law Law[S], s S, now law.Good(s) == true, t Clock) law.Good(At(law, s, t)) == true {
	switch t {
	case Zero():
		return now
	case Tick(w):
		return ByLogic(law.Good(law.Next(At(law, s, w))), law.Keep(At(law, s, w)), Always(law, s, now, w))
	}
}

proof At[S any](law Law[S], s S, t Clock) S {
	switch t {
	case Zero():
		return s
	case Tick(w):
		return law.Next(At(law, s, w))
	}
}
`

// TestSharedPackage has packages that use what the .cube files of another one declare.
func TestSharedPackage(t *testing.T) {
	const deep = "package deep\n\npure func Implies(a, b bool) bool { return !a || b }\n"
	for _, c := range []struct{ name, imports, src, want string }{
		{"a pure func", "", `pure func F() bool { return shared.Small(3) }
proof Is() F() == true { return ByLogic(F()) }`, ""},
		{"what a pure func ensures", "", `pure func F(n int) int ensures result == 2*n { return shared.Twice(n) }`, ""},
		{"a checked func", "", `checked func F(n int) int requires 0 <= n && n < 9 ensures result == n + 2 { return shared.Add(shared.Add(n)) }`, ""},
		{"a checked func, wrongly", "", `checked func F(n int) int { return shared.Add(n) }`, "shared.Add requires"},
		{"a struct", "", `pure func F(p shared.Pair) bool ensures result { return p.Later <= p.Second }`, ""},
		{"a method", "", `pure func F(p shared.Pair) int ensures result == p.Second { return p.Twice().Second }`, ""},
		{"a struct, wrongly", "", `pure func F() shared.Pair { return shared.Pair{Later: 3, Second: 2} }`, "can't prove"},
		{"a proof", "", `proof F(a, b int, x shared.Less(a, 5) == true, y shared.Less(5, b) == true) shared.Less(a, b) == true { return shared.LessThan(a, 5, b, x, y) }`, ""},
		{"a proof of something else", "", `proof F(a, b int, x shared.Less(a, 5) == true, y shared.Less(5, b) == true) shared.Less(b, a) == true { return shared.LessThan(a, 5, b, x, y) }`, "mismatch"},
		{"induction", "", `proof Same(t shared.Clock) shared.Later(t, shared.Zero()) == t {
	switch t {
	case shared.Zero():
		return func(along Interval) shared.Clock { return shared.Zero() }
	case shared.Tick(w):
		return func(along Interval) shared.Clock { return shared.Tick(Same(w)(along)) }
	}
}`, ""},
		{"induction without a case", "", `proof Same(t shared.Clock) shared.Later(t, shared.Zero()) == t {
	switch t {
	case shared.Zero():
		return func(along Interval) shared.Clock { return shared.Zero() }
	}
}`, "Tick"},
		{"a generic data type", "", `proof F(n int) shared.Maybe[int] { return shared.Just(n) }`, ""},
		{"the wrong type in it", "", `proof F(n int) shared.Maybe[string] { return shared.Just(n) }`, "mismatch"},
		{"the constructor alone", "", "data Maybe { Nothing(); Just() }\n\nproof F() Maybe { return shared.Just(3) }", "is needed here"},
		{"a law", "", `pure func good(n int) bool { return n == 0 }
pure func next(n int) int { return n * 2 }
proof law() shared.Law[int] { return shared.Law[int]{Good: good, Next: next, Keep: func(n int) deep.Implies(good(n), good(next(n))) == true { return ByLogic(deep.Implies(good(n), good(next(n)))) }} }
proof F(t shared.Clock) good(shared.At(law(), 0, t)) == true { return shared.Always(law(), 0, ByLogic(good(0)), t) }`, ""},
		{"a law that isn't one", "", `pure func good(n int) bool { return n == 0 }
pure func next(n int) int { return n + 1 }
proof law() shared.Law[int] { return shared.Law[int]{Good: good, Next: next, Keep: func(n int) deep.Implies(good(n), good(next(n))) == true { return ByLogic(deep.Implies(good(n), good(next(n)))) }} }`, "can't prove"},
		{"a law without a proof", "", `pure func good(n int) bool { return n == 0 }
proof law() shared.Law[int] { return shared.Law[int]{Good: good, Next: good} }`, "p.cube"},
		{"a proof in a pure func", "", `pure func F() int { return shared.At }`, "is a proof"},
		{"a small letter", "", `pure func F(n int) int { return shared.hidden(n) }`, "only its own package can use it"},
		{"it isn't there", "", `pure func F(n int) int { return shared.Missing(n) }`, "shared.Missing"},
		{"a switch in Go that runs", "", `pure func F(t shared.Clock) int {
	switch t {
	case shared.Zero():
		return 0
	case shared.Tick(w):
		return 1
	}
}`, "take such a value apart"},
		{"a copy for Go", "", "pure type Box[A any] = []A\n\npure func F(x []int) []int { return shared.Same[Box, int](x) }", "only works in its own package"},
		{"another name for the package", `s "example.com/m/shared"`, `proof F(a, b int, x s.Less(a, 5) == true, y s.Less(5, b) == true) s.Less(a, b) == true { return s.LessThan(a, 5, b, x, y) }`, ""},
		{"its own names", "", `pure func Small(n int) bool { return n < 30 }
pure func Later(n int) int { return n }
proof F(n int, x Small(n) == true) shared.Small(n) == true { return ByLogic(shared.Small(n), x) }`, "can't prove"},
	} {
		t.Run(c.name, func(t *testing.T) {
			im := c.imports
			if im == "" {
				im = `"example.com/m/shared"`
			}
			if strings.Contains(c.src, "deep.") {
				im += "\n\t\"example.com/m/deep\""
			}
			out, err := buildModule(t, map[string]string{"deep/d.cube": deep, "shared/s.cube": sharedCube, "p/p.cube": "package p\n\nimport (\n\t" + im + "\n)\n\n" + c.src + "\n"}, "p")
			switch {
			case c.want == "" && err != nil:
				t.Error(err)
			case c.want != "" && err == nil:
				t.Errorf("accepted: %s", out)
			case c.want != "" && !strings.Contains(err.Error(), c.want):
				t.Errorf("want %q, but got: %v", c.want, err)
			}
			if err != nil {
				t.Logf("%.300s", err)
			}
		})
	}
}

// TestSharedMistakes has packages that are wrong together.
func TestSharedMistakes(t *testing.T) {
	const use = "package p\n\nimport \"example.com/m/a\"\n\nproof F(n int) a.Is(n) == true { return a.All(n) }\n"
	for _, c := range []struct {
		name  string
		files map[string]string
		want  string
	}{
		{"right", map[string]string{"p/p.cube": use, "a/a.cube": "package a\n\npure func Is(n int) bool { return n == n }\n\nproof All(n int) Is(n) == true { return ByLogic(Is(n)) }\n"}, ""},
		{"a wrong proof that nobody has checked", map[string]string{"p/p.cube": use, "a/a.cube": "package a\n\npure func Is(n int) bool { return n == 3 }\n\nproof All(n int) Is(n) == true { return ByLogic(Is(n)) }\n"}, "a.cube:5"},
		{"a wrong proof in a test", map[string]string{"p/p.cube": use, "a/a.cube": "package a\n\npure func Is(n int) bool { return n == 3 }\n", "a/a_test.cube": "package a\n\ntrusted proof All(n int) Is(n) == true\n"}, "a.All"},
		{"the same trusted name in two packages", map[string]string{"p/p.cube": "package p\n\nimport (\n\t\"example.com/m/a\"\n\t\"example.com/m/b\"\n)\n\nchecked func F() int { return a.Is() + b.Is() }\n", "a/a.cube": "package a\n\nimport \"os\"\n\ntrusted func os.Getpid() int\n\tensures result == 1\n\nchecked func Is() int\n\tensures result == 1\n{\n\treturn os.Getpid()\n}\n", "b/b.cube": "package b\n\nimport \"os\"\n\ntrusted func os.Getpid() int\n\tensures result == 2\n\nchecked func Is() int\n\tensures result == 2\n{\n\treturn os.Getpid()\n}\n"}, "os.Getpid"},
		{"in a circle", map[string]string{"p/p.cube": use, "a/a.cube": "package a\n\nimport \"example.com/m/b\"\n\npure func Is(n int) bool { return b.Is(n) }\n", "b/b.cube": "package b\n\nimport \"example.com/m/a\"\n\npure func Is(n int) bool { return a.Is(n) }\n"}, "p.cube:3:8: these packages import each other"},
		{"a proof that uses itself through the other package", map[string]string{"p/p.cube": "package p\n\nimport \"example.com/m/a\"\n\nproof F(n int) (n == 3) == true { return a.F(n) }\n", "a/a.cube": "package a\n\nimport \"example.com/m/p\"\n\nproof F(n int) (n == 3) == true { return p.F(n) }\n"}, "import"},
		{"a syntax error there", map[string]string{"p/p.cube": use, "a/a.cube": "package a\n\npure func Is(n int bool { return true }\n"}, "a.cube"},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, err := buildModule(t, c.files, "p")
			switch {
			case c.want == "" && err != nil:
				t.Error(err)
			case c.want != "" && err == nil:
				t.Error("accepted")
			case c.want != "" && !strings.Contains(err.Error(), c.want):
				t.Errorf("want %q, but got: %v", c.want, err)
			}
			if err != nil {
				t.Logf("%.300s", err)
			}
		})
	}
}

// buildModule checks one package of a module, writes its Go, and compiles that.
func buildModule(t *testing.T, files map[string]string, pkg string) (string, error) {
	t.Helper()
	root := t.TempDir()
	files["go.mod"] = "module example.com/m\n\ngo 1.24\n"
	for name, src := range files {
		path := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	out, err := buildDir(filepath.Join(root, pkg), true)
	if err != nil {
		return out, err
	}
	for name := range files {
		if dir := filepath.Dir(name); dir != "." && dir != pkg {
			if _, err := buildDir(filepath.Join(root, dir), true); err != nil {
				t.Errorf("%s: %v", dir, err)
			}
		}
	}
	cmd := exec.Command("go", "vet", "./...")
	cmd.Dir = root
	if text, err := cmd.CombinedOutput(); err != nil {
		t.Errorf("the Go that comes out: %s", text)
	}
	return out, nil
}

// TestKubeMistakes breaks what the controllers share, in one place each. That package has to notice.
func TestKubeMistakes(t *testing.T) {
	const cluster, theorem = "cluster.cube", "theorem.cube"
	editPackage(t, "kube", []edit{
		{"as it is", cluster, "Changed(s, w)\n", "Changed(s, w)\n", ""},
		{"a run can stop anywhere", cluster, "return again || c.Due || m.Settled(c.State)", "return true", "can't prove"},
		{"a good run can end anywhere", cluster, "return !good || m.Settled(c.State) || c.Helped", "return true", "can't prove"},
		{"any request helps", cluster, "Helped: c.Helped || m.Steps(to) < m.Steps(c.State)", "Helped: true", "can't prove"},
		{"a run starts with help", cluster, "Due: more, Running: true, Helped: false", "Due: more, Running: true, Helped: true", "can't prove"},
		{"it helps in the next run too", cluster, "Due: c.Due || again, Running: false, Helped: false", "Due: c.Due || again, Running: false, Helped: c.Helped", "can't prove"},
		{"steps may be too large", cluster, " && steps <= 1000000", "", "can't prove"},
		{"requests come from anywhere", cluster, "return c.Running || StaysSettled(", "return true || StaysSettled(", "can't prove"},
		{"any request will do", cluster, "return Near(m.Steps(s), m.Steps(Apply(m, s, w)), Same(s, Apply(m, s, w)))", "return true", "can't prove"},
		{"a request may change it for fun", cluster, "return Near(m.Steps(s), m.Steps(Apply(m, s, w)), Same(s, Apply(m, s, w)))", "return m.Steps(Apply(m, s, w)) <= m.Steps(s)", "can't prove"},
		{"a crash empties the queue", cluster, "Due: true, Running: false", "Due: false, Running: false", "can't prove"},
		{"a change is missed", cluster, "Due: c.Due || m.Heard(c.State, to), Running: c.Running, Helped: c.Helped}", "Due: c.Due, Running: c.Running, Helped: c.Helped}", "can't prove"},
		{"others can do anything", cluster, "if m.May(c.State, to) {", "if true {", "can't prove"},
		{"others may go on", cluster, "	case Starts(more):\n		return true\n	case Ends(good, again):\n		return true\n	case Restarts():\n		return true\n	case Others(to):\n		return false", "	case Starts(more):\n		return true\n	case Ends(good, again):\n		return true\n	case Restarts():\n		return true\n	case Others(to):\n		return true", "can't prove"},
		{"steps needn't count", cluster, "return 0 <= steps && steps <= 1000000 && settled == (steps == 0) }", "return 0 <= steps && steps <= 1000000 }", "can't prove"},
		{"steps may be below zero", cluster, "return 0 <= steps && steps <= 1000000 && settled == (steps == 0) }", "return steps <= 1000000 && settled == (steps == 0) }", "can't prove"},
		{"nobody hears that it broke", cluster, "return !before || !may || heard || now }", "return true }", "can't prove"},
		{"every request is a fine one", theorem, "return g.Fine(c.State, w)", "return true", "can't prove"},
		{"a request that isn't safe", theorem, "return !before || !fine || !takes || now }", "return true }", "can't prove"},
		{"without the contract", theorem, "does(t), calm(t),", "calm(t), calm(t),", "mismatch"},
		{"nothing ever starts", theorem, "turn, ends, works, t)", "ends, ends, works, t)", "mismatch"},
	})
}

// TestKubeTheorems uses the two theorems for real controllers.
func TestKubeTheorems(t *testing.T) {
	needsKubernetes(t)
	gocube := buildGocube(t)
	const world = "kube.World[State], kube.Event[State, Write], func(c kube.World[State], e kube.Event[State, Write]) kube.World[State] { return kube.After(controller(), c, e) }"
	const since = "kube.Since[" + world + "](h, from)"
	getsThere := func(does string) string {
		return `import "github.com/swist/gocube/controllers/kube"

proof matchesInTheEnd(h kube.History[` + world + `], from kube.Moment,
	starts kube.GoingOn(controller(), h.At(kube.Start())) == true,
	wakes func(t kube.Moment) kube.Wakes(controller(), h.At(t), h.What(t)) == true,
	calm func(t kube.Moment) kube.IsCalm(h.What(kube.Later(t, from))) == true,
	` + does + `
	turn func(t kube.Moment, due kube.Waits(h.At(kube.Later(t, from)).Due, h.At(kube.Later(t, from)).Running) == true) kube.Sometime[func(u kube.Moment) bool { return kube.IsStart(h.What(kube.Later(u, from))) }, t],
	ends func(t kube.Moment, on kube.IsBusy(h.At(kube.Later(t, from))) == true) kube.Sometime[func(u kube.Moment) bool { return kube.IsStop(h.What(kube.Later(u, from))) }, t],
	works func(t kube.Moment) kube.Works[` + world + `, ` + since + `, kube.IsStop[State, Write], kube.IsGood[State, Write], kube.SameState[State], t],
) kube.Settled[func(t kube.Moment) any { return settled(h.At(t).State) == true }] {
	return kube.GetsThere(controller(), h, from, starts, wakes, calm, does, turn, ends, works)
}
`
	}
	const safe = `import "github.com/swist/gocube/controllers/kube"

proof neverLeftBehind(h kube.History[` + world + `],
	starts safe(h.At(kube.Start()).State) == true,
	fine func(t kube.Moment) kube.Guards(controller(), guard(), h.At(t), h.What(t)) == true,
	t kube.Moment) safe(h.At(t).State) == true {
	return kube.AlwaysSafe(controller(), guard(), h, starts, fine, t)
}
`
	for _, c := range []struct{ name, dir, src, want string }{
		{"gets there", "website", getsThere("does func(t kube.Moment) kube.Kept(controller(), h.At(kube.Later(t, from)), h.What(kube.Later(t, from))) == true,"), ""},
		{"gets there without the contract", "website", getsThere("does func(t kube.Moment) kube.IsCalm(h.What(kube.Later(t, from))) == true,"), "mismatch"},
		{"always safe", "bucket", safe, ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			files := filesOf(t, c.dir)
			files["theorem.cube"] = "package " + c.dir + "\n\n" + c.src
			out, err := checkInControllers(t, gocube, files)
			if (err == nil) != (c.want == "") || !strings.Contains(out, c.want) {
				t.Errorf("want %q, but got: %.900s", c.want, out)
			}
		})
	}
}
