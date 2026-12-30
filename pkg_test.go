package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// module writes files into a new module and returns its directory.
func module(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	write(t, dir, "go.mod", "module m\n\ngo 1.27\n")
	for name, src := range files {
		write(t, dir, name, src)
	}
	return dir
}

func write(t *testing.T, dir, name, src string) {
	t.Helper()
	if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
}

func read(t *testing.T, dir, name string) string {
	t.Helper()
	b, err := os.ReadFile(filepath.Join(dir, name))
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

func goTool(t *testing.T, dir string, args ...string) string {
	t.Helper()
	cmd := exec.Command("go", args...)
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go %s: %v\n%s", strings.Join(args, " "), err, out)
	}
	return string(out)
}

const natCube = `package m

data Nat { Zero(); Succ(n Nat) }
`

// a.cube comes first in the alphabet but uses z.cube.
const doubleCube = `package m

pure func Double(n Nat) Nat {
	switch n {
	case Zero(): return Zero()
	case Succ(m): return Succ(Succ(Double(m)))
	}
}

func Count(n Nat) int { if n.tag == 0 { return 0 }; return 1 + Count(n.c1.f0) }
`

func TestPackage(t *testing.T) {
	dir := module(t, map[string]string{
		"a.cube": doubleCube, "z.cube": natCube,
		"main_test.go": `package m
import "testing"
func TestDouble(t *testing.T) { if Count(Double(Succ(Succ(Zero())))) != 4 { t.Fatal() } }
`})
	if _, err := buildDir(dir, false); err == nil || !strings.Contains(err.Error(), "out of date") {
		t.Errorf("verify before build: %v", err)
	}
	if _, err := buildDir(dir, true); err != nil {
		t.Fatal(err)
	}
	if _, err := buildDir(dir, false); err != nil {
		t.Errorf("verify after build: %v", err)
	}
	goTool(t, dir, "test", "-cover", ".")

	// git on Windows may change the line ends.
	for _, f := range []string{"a.cube", "a.go", "z.go"} {
		write(t, dir, f, strings.ReplaceAll(read(t, dir, f), "\n", "\r\n"))
	}
	if _, err := buildDir(dir, false); err != nil {
		t.Errorf("verify with \\r\\n: %v", err)
	}

	// A failing proof leaves the old Go alone.
	old := read(t, dir, "z.go")
	write(t, dir, "z.cube", natCube+"proof P() Path(Nat, Zero(), Succ(Zero())) { return func(i Interval) Nat { return Zero() } }\n")
	if _, err := buildDir(dir, true); err == nil || !strings.Contains(err.Error(), "z.cube:4:") {
		t.Errorf("want an error in z.cube:4, got %v", err)
	}
	if read(t, dir, "z.go") != old {
		t.Error("z.go changed")
	}
}

// A copy of a template goes in the file that uses it, with that file's imports.
func TestPackageCopies(t *testing.T) {
	dir := module(t, map[string]string{
		"lib.cube": `package m
pure type Slice[A any] = []A
pure func Same[F[_] any, A any](x F[A]) F[A] { return x }
pure func Two[A any](x A) []A { return Build[A](2, func(i int) A { return x }) }
`,
		"use.cube": `package m
import "time"
func Wait(xs []time.Duration) []time.Duration { return Same[Slice, time.Duration](xs) }
`,
		"use_test.cube": `package m
import "testing"
func TestSame(t *testing.T) { if len(Same[Slice, int](Two(3))) != 2 { t.Fatal() } }
`,
		"plain.go": "package m\n\nvar Same_Slice = 1\n",
	})
	if _, err := buildDir(dir, true); err != nil {
		t.Fatal(err)
	}
	goTool(t, dir, "vet", ".")
	goTool(t, dir, "test", ".")
}

// A checked func in one file can use one in a file that comes later, and an error
// gives the lines as they are in the file.
func TestPackageOwns(t *testing.T) {
	files := map[string]string{
		"z.cube": "package m\n\npure type T struct { X int }\n\nchecked func Close(p *T) requires owns(p) { }\n",
		"a.cube": "package m\n\nchecked func F(p *T) requires owns(p) {\n\tClose(p)\n}\n",
	}
	dir := module(t, files)
	if _, err := buildDir(dir, true); err != nil {
		t.Fatal(err)
	}
	goTool(t, dir, "vet", ".")
	files["a.cube"] = strings.Replace(files["a.cube"], "Close(p)\n", "Close(p)\n\tp.X = 1\n", 1)
	_, err := buildDir(module(t, files), true)
	if err == nil || !strings.Contains(err.Error(), "a.cube:5:2") || !strings.Contains(err.Error(), "Close took p on line 4") {
		t.Error(err)
	}
}

func TestPackageTrusts(t *testing.T) {
	files := map[string]string{
		"trusted.cube": `package m
import "errors"
trusted func errors.New(text string) error
	ensures err != nil
trusted var errSmall error
	ensures errSmall != nil
trusted func limit() int
	ensures 0 < result
`,
		"plain.go": `package m
import "errors"
var errSmall = errors.New("small")
func limit() int { return 3 }
func Try(n int) string { if _, err := Check(n); err != nil { return err.Error() }; return "fine" }
`,
		"a.cube": `package m
import "errors"

checked func Check(n int) (int, error)
	ensures err != nil || 0 < result
{
	if n < 0 { return 0, errSmall }
	if n > limit() { return 0, errors.New("big") }
	if n == 0 { return 1, nil }
	return n, nil
}
`,
		"m_test.go": `package m
import "testing"
func TestTry(t *testing.T) { if Try(-1)+Try(2)+Try(9) != "smallfinebig" { t.Fatal(Try(-1), Try(2), Try(9)) } }
`}
	dir := module(t, files)
	if _, err := buildDir(dir, true); err != nil {
		t.Fatal(err)
	}
	goTool(t, dir, "test", ".")

	// The same name for another package.
	files["a.cube"] = strings.Replace(files["a.cube"], `import "errors"`, `import errors "m/other/errors"`, 1)
	if _, err := buildDir(module(t, files), true); err == nil || !strings.Contains(err.Error(), "errors is m/other/errors here and errors in trusted.cube") && !strings.Contains(err.Error(), "errors is errors here and m/other/errors in a.cube") {
		t.Errorf("another errors: %v", err)
	}
	files["a.cube"] = strings.Replace(files["a.cube"], `import errors "m/other/errors"`, `import "m/other/go-errors"`, 1)
	if _, err := buildDir(module(t, files), true); err == nil || !strings.Contains(err.Error(), "give it that name") {
		t.Errorf("an unclear errors: %v", err)
	}
}

func TestPackageReject(t *testing.T) {
	for _, c := range []struct {
		name  string
		files map[string]string
		msg   string
	}{
		{"a file written by hand", map[string]string{"z.cube": natCube, "z.go": "package m\n"}, "isn't generated"},
		{"a leftover", map[string]string{"gone.go": header("gone.cube") + "\npackage m\n"}, "isn't there any more"},
		{"int redefined elsewhere", map[string]string{"z.cube": natCube, "b.go": "package m\n\ntype int string\n"}, "int is redefined"},
		{"len redefined elsewhere", map[string]string{"z.cube": natCube, "b.go": "package m\n\nfunc len(any) int { return 0 }\n"}, "len is redefined"},
		{"true redefined elsewhere", map[string]string{"z.cube": natCube, "b.go": "package m\n\nconst true = false\n"}, "true is redefined"},
		{"int redefined in another cube", map[string]string{"z.cube": natCube, "b.cube": "package m\n\ntype int string\n"}, "int is redefined"},
		{"Build redefined elsewhere", map[string]string{"b.go": "package m\n\nfunc Build() {}\n",
			"z.cube": "package m\n\npure func Two(x int) []int { return Build[int](2, func(i int) int { return x }) }\n"}, "Build is redefined"},
		{"an open brace", map[string]string{"a.cube": "package m\n\nfunc f() {\n", "z.cube": natCube}, "a.cube:3:10: this { is never closed"},
		{"an open comment", map[string]string{"a.cube": "package m\n/* oops\n", "z.cube": natCube}, "a.cube:2:1"},
		{"a circle", map[string]string{
			"a.cube": "package m\n\npure func A(n int) int { return B(n) }\npure func A2(n int) int { return A(n) }\n",
			"b.cube": "package m\n\npure func B(n int) int { return A2(n) }\n"}, "use each other's"},
		{"declared twice", map[string]string{"a.cube": natCube, "z.cube": natCube}, "already"},
		{"build tags", map[string]string{"z.cube": "//go:build linux\n\n" + natCube}, "build tags"},
		{"a forged mark", map[string]string{"z.cube": natCube + fileMark + "x\n"}, "can't contain"},
	} {
		_, err := buildDir(module(t, c.files), true)
		if err == nil {
			t.Errorf("%s: accepted", c.name)
		} else if !strings.Contains(err.Error(), c.msg) {
			t.Errorf("%s: wrong error: %v", c.name, err)
		}
	}
}

func TestAlone(t *testing.T) {
	ignored := "//go:build ignore\n\npackage main\n\nproof Wrong(n int) Path(int, n, 0) { return func(i Interval) int { return n } }\n"
	dir := module(t, map[string]string{"z.cube": natCube, "x.cube": ignored, "y.cube": ignored})
	if _, err := buildDir(dir, true); err != nil {
		t.Error(err)
	}
	if _, err := os.Stat(filepath.Join(dir, "x.go")); err == nil {
		t.Error("x.go was written")
	}
}

func TestShop(t *testing.T) {
	for _, dir := range []string{"shop", "events", "stock", "digest", "pool"} {
		if _, err := buildDir(dir, false); err != nil {
			t.Error(err)
		}
	}
}
