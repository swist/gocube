package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// lesson33 gives the lesson without its main.
func lesson33(t *testing.T) string {
	src, err := os.ReadFile("examples/lesson33.cube")
	if err != nil {
		t.Fatal(err)
	}
	before, _, _ := strings.Cut(string(src), "func main()")
	return before
}

func TestConversionsInGo(t *testing.T) {
	_, out, err := process("lesson33", []byte(lesson33(t)))
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"return Build(len(all), func(i int) V3 { return V2ToV3(V1ToV2(all[i])) })",
		"return Build(len(all), func(i int) V1 { return V2ToV1(V3ToV2(all[i])) })",
		"return func(a V3) V3 { return V2ToV3(V1ToV2(TogglePause(V2ToV1(V3ToV2(a))))) }",
	} {
		if !strings.Contains(string(out), want) {
			t.Errorf("this isn't in the Go: %s\n%s", want, out)
		}
	}
	if strings.Contains(string(out), "Survives") || strings.Contains(string(out), "Transport") {
		t.Errorf("something of a proof is left:\n%s", out)
	}
}

// More shapes. Each result is there twice: as a proof, so the checker computes it, and in
// what Go prints.
const moreConversions = `
pure type Pair[A, B any] struct {
	First  A
	Second B
}

pure func Next(n int) int { return n + 1 }
pure func Previous(n int) int { return n - 1 }

proof Up() Path(any, int, int) {
	return PathFromConversion(int, int, Next, Previous, func(n int) Path(int, n, n) { return Stay(n) }, func(n int) Path(int, n, n) { return Stay(n) })
}

proof Reverse[A, B any](aToB Path(any, A, B)) Path(any, B, A) {
	return func(along Interval) any {
		return CloseBox(any, 0, 1, A,
			When(along == 0, func(up Interval) any { return aToB(up) }),
			When(along == 1, func(up Interval) any { return A }))
	}
}

pure func Rename(x Pair[int, V1], n int) Pair[int, V2] {
	return Transport(func(i Interval) any { return Pair[Up()(i), V1IsV2()(i)] }, 0, 1, x)
}

pure func Literal(x V1) Pair[int, V2] {
	return Transport(func(i Interval) any { return Pair[int, V1IsV2()(i)] }, 0, 1, Pair[int, V1]{First: 1, Second: x})
}

pure func Backwards(n int) int {
	return Transport(func(i Interval) any { return Reverse(Up())(i) }, 0, 1, n)
}

pure func Nested(x int, i int, a int) [][]int {
	return Transport(func(k Interval) any { return [][]Up()(k) }, 0, 1,
		Transport(func(k Interval) any { return [][]Up()(k) }, 0, 1, [][]int{{x, i}, {a}}),
	)
}

pure func Same(x V1) V1 { return Transport(func(i Interval) any { return V1 }, 0, 1, x) }

pure func Apply(f func(int) int) int { return f(10) * 2 }

// A func that takes a func: the inner one goes the other way.
pure func Twisted() func(func(int) int) int {
	return Transport(func(i Interval) any { return func(func(Up()(i)) Up()(i)) Up()(i) }, 0, 1, Apply)
}

pure func Triple(n int) int { return n * 3 }

proof CheckA() Backwards(5) == 4 { return Stay(4) }
proof CheckB() Twisted()(Triple) == 65 { return Stay(65) }
proof CheckC() Rename(Pair[int, V1]{7, V1{true, 2}}, 0) == Pair[int, V2]{8, V2{2, Paused()}} { return Stay(Pair[int, V2]{8, V2{2, Paused()}}) }
proof CheckD() Nested(1, 2, 3)[0][1] == 4 { return Stay(4) }
proof CheckE() Literal(V1{true, 2}).Second.State == Paused() { return Stay(Paused()) }

func main() {
	fmt.Println(Backwards(5), Twisted()(Triple), Rename(Pair[int, V1]{7, V1{true, 2}}, 0), Nested(1, 2, 3), Literal(V1{true, 2}), Same(V1{true, 2}))
}
`

func TestConversionsRun(t *testing.T) {
	src := strings.Replace(lesson33(t), "//go:build ignore", "", 1) + moreConversions
	_, out, err := process("more", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(t.TempDir(), "main.go")
	if err := os.WriteFile(file, out, 0o644); err != nil {
		t.Fatal(err)
	}
	printed, err := exec.Command("go", "run", file).CombinedOutput()
	if err != nil {
		t.Fatalf("%v\n%s\n%s", err, printed, out)
	}
	if want := "4 65 {8 {2 {1}}} [[3 4] [5]] {1 {2 {1}}} {true 2}\n"; string(printed) != want {
		t.Errorf("got %swant %s%s", printed, want, out)
	}
}

func TestConversionsReject(t *testing.T) {
	base := lesson33(t)
	line := `Transport(func(i Interval) any { return `
	for _, c := range []struct{ name, src, msg string }{
		{"a path that nobody knows", `pure func F[aToB Path(any, V1, V2)](x V1) V2 { return ` + line + `aToB(i) }, 0, 1, x) }`, "isn't known which conversion aToB is"},
		{"a proof does the work", `proof Fwd(x V1) V2 { return V1ToV2(x) }
proof P() Path(any, V1, V2) { return PathFromConversion(V1, V2, Fwd, V2ToV1, V1Survives, V2Survives) }
pure func F(x V1) V2 { return ` + line + `P()(i) }, 0, 1, x) }`, "Fwd, which is a proof"},
		{"no name", `proof P() Path(any, V1, V2) { return PathFromConversion(V1, V2, func(x V1) V2 { return V1ToV2(x) }, V2ToV1, V1Survives, V2Survives) }
pure func F(x V1) V2 { return ` + line + `P()(i) }, 0, 1, x) }`, "no name of its own"},
		{"another meaning for the name", `pure func F(V1ToV2 int, x V1) V2 { return ` + line + `V1IsV2()(i) }, 0, 1, x) }`, "means something else"},
		{"another meaning for len", `pure func F(len int, x []V1) []V2 { return ` + line + `[]V1IsV2()(i) }, 0, 1, x) }`, "means something else"},
		{"map", `pure func F(x map[string]V1) map[string]V2 { return ` + line + `map[string]V1IsV2()(i) }, 0, 1, x) }`, "no conversion for the type"},
		{"pointer", `pure func F(x *V1) *V2 { return ` + line + `*V1IsV2()(i) }, 0, 1, x) }`, "no conversion for the type"},
		{"any type", `pure type Pair[A, B any] struct { First A; Second B }
pure func F[T any](x Pair[T, V1]) Pair[T, V2] { return ` + line + `Pair[T, V1IsV2()(i)] }, 0, 1, x) }`, "T can be any type"},
		{"halfway", `pure func F(x V1) V1 { return ` + line + `V1 }, 0, i, x) }`, "undefined: i"},
		{"wrong direction", `pure func F(x V1) V2 { return ` + line + `V1IsV2()(i) }, 1, 0, x) }`, "mismatch"},
		{"copies", `pure func F[M func[A any](A) A](x V1) V2 { return ` + line + `V1IsV2()(i) }, 0, 1, x) }`, "a copy for each"},
		{"checked", `checked func F(x V1) V2 { return ` + line + `V1IsV2()(i) }, 0, 1, x) }`, "put that in a pure func"},
		{"wrong back", `pure func Wrong(x V2) V1 { return V1{Paused: false, Replicas: x.Replicas} }
proof P() Path(any, V1, V2) { return PathFromConversion(V1, V2, V1ToV2, Wrong, V1Survives, V2Survives) }`, "mismatch"},
	} {
		if _, _, err := process(c.name, []byte(base+c.src)); err == nil {
			t.Errorf("%s: accepted", c.name)
		} else if !strings.Contains(err.Error(), c.msg) {
			t.Errorf("%s: wrong error: %v", c.name, err)
		}
	}
}

func TestNewFieldExample(t *testing.T) {
	src, err := os.ReadFile("examples/newfield.cube")
	if err != nil {
		t.Fatal(err)
	}
	if _, _, err := process("newfield", src); err == nil || !strings.Contains(err.Error(), `Zone: ""`) {
		t.Errorf("want an error about Zone, got %v", err)
	}
}
