package main

import (
	"go/ast"
	"go/importer"
	goparser "go/parser"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

const functors = `package main
pure func Identity[A any](x A) A { return x }
proof Stay[A any](x A) Path(A, x, x) { return func(along Interval) A { return x } }
pure type Functor[F[_] any] struct {
	Map func[A, B any](f func(A) B, x F[A]) F[B]
	MapIdentity proof[A any](x F[A]) Path(F[A], Map[A, A](Identity[A], x), x)
}
pure type Slice[A any] = []A
pure func MapSlice[A, B any](f func(A) B, xs Slice[A]) Slice[B] { return Build[B](len(xs), func(i int) B { return f(xs[i]) }) }
proof MapSliceIdentity[A any](xs Slice[A]) Path(Slice[A], MapSlice[A, A](Identity[A], xs), xs) { return Stay[Slice[A]](xs) }
pure var SliceFunctor = Functor[Slice]{Map: MapSlice, MapIdentity: MapSliceIdentity}
pure type Reader[E, A any] = func(E) A
pure func MapReader[E, A, B any](f func(A) B, r Reader[E, A]) Reader[E, B] { return func(e E) B { return f(r(e)) } }
proof MapReaderIdentity[E, A any](r Reader[E, A]) Path(Reader[E, A], MapReader[E, A, A](Identity[A], r), r) { return Stay[Reader[E, A]](r) }
pure var ReaderFunctor[E any] = Functor[Reader[E]]{Map: MapReader[E], MapIdentity: MapReaderIdentity[E]}
pure func Twice[F[_] any, M Functor[F], A any](f func(A) A, x F[A]) F[A] { return M.Map[A, A](f, M.Map[A, A](f, x)) }
`

func compile(t *testing.T, src string) string {
	t.Helper()
	_, out, err := process("f.cube", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	f, err := goparser.ParseFile(fset, "f.go", out, 0)
	if err != nil {
		t.Fatal(err)
	}
	conf := types.Config{Importer: importer.ForCompiler(fset, "source", nil)}
	if _, err := conf.Check("p", fset, []*ast.File{f}, nil); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	return string(out)
}

func TestSpecialise(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		"from Go":              {`func G() []int { return Twice[Slice, SliceFunctor](func(x int) int { return x }, []int{1}) }`, "Twice_SliceFunctor("},
		"from a pure func":     {`pure func G(xs []int) []int { return Twice[Slice, SliceFunctor, int](Identity[int], xs) }`, "Twice_SliceFunctor[int]("},
		"with a type argument": {`func G() int { return Twice[Reader[int], ReaderFunctor[int]](func(x int) int { return x+1 }, func(x int) int { return x })(1) }`, "Twice_ReaderFunctor_int("},
		"with the caller's type parameter": {`pure func G[A, E any](r Reader[E, A], f func(A) A) Reader[E, A] { return Twice[Reader[E], ReaderFunctor[E], A](f, r) }`,
			"Twice_ReaderFunctor_T1_[E, A]("},
		"through two templates, with the caller's type parameter": {`pure func Four[F[_] any, M Functor[F], A any](f func(A) A, x F[A]) F[A] { return Twice[F, M, A](f, Twice[F, M, A](f, x)) }
pure func G[A any](r Reader[A, A], f func(A) A) Reader[A, A] { return Four[Reader[A], ReaderFunctor[A], A](f, r) }
func H() int { return G(func(x int) int { return x }, func(x int) int { return x + 1 })(3) }`, "Four_ReaderFunctor_T1_[A, A]("},
		"a method-like use":  {`func G() []string { return SliceFunctor.Map(func(x int) string { return "" }, []int{1}) }`, "MapSlice(func"},
		"an unknown Go type": {"type Mine struct{}\nfunc G() []Mine { return Twice[Slice, SliceFunctor, Mine](func(x Mine) Mine { return x }, nil) }", "Twice_SliceFunctor[Mine]("},
		"a bundle in a bundle": {`pure type Pointed[F[_] any] struct { Functor Functor[F]; Make func[A any](x A) F[A] }
pure func One[A any](x A) Slice[A] { return Build[A](1, func(i int) A { return x }) }
pure var SlicePointed = Pointed[Slice]{Functor: SliceFunctor, Make: One}
pure func Go[F[_] any, P Pointed[F]](x int) F[int] { return Twice[F, P.Functor, int](Identity[int], P.Functor.Map[int, int](Identity[int], P.Make[int](x))) }
func G() []int { return Go[Slice, SlicePointed](3) }`, "MapSlice[int, int](Identity[int], One[int](x))"},
		"a value, not a function": {`pure type Monoid[A any] struct { Zero A; Add func(x, y A) A }
pure var Sum = Monoid[int]{Zero: 0, Add: func(x, y int) int { return x + y }}
pure func Fold[A any, M Monoid[A]](xs []A) A { t := M.Zero; for _, x := range xs { t = M.Add(t, x) }; return t }
func G() int { return Fold[int, Sum]([]int{1}) }`, "t := (0)"},
		"a name that is taken": {"func Twice_SliceFunctor() {}\nfunc G() []int { return Twice[Slice, SliceFunctor](func(x int) int { return x }, []int{1}) }", "Twice_SliceFunctor_2("},
		"names that look the same": {`pure type Reader_int[A any] = []A
pure func Same[F[_] any, A any](x F[A]) F[A] { return x }
func G() { Same[Reader_int]([]int{}); Same[Reader[int]](func(int) int { return 1 }) }`, "Same_Reader_int_2("},
		"law beside the function": {`pure func One[F[_] any, Map func[A, B any](f func(A) B, x F[A]) F[B], Law func[A any](x F[A]) Path(F[A], Map[A, A](Identity[A], x), x), A any](x F[A]) F[A] { return Map[A, A](Identity[A], x) }
func G() []int { return One[Slice, MapSlice, MapSliceIdentity]([]int{1}) }`, "One_Slice_MapSlice("},
	} {
		t.Run(name, func(t *testing.T) {
			if out := compile(t, functors+c.src); !strings.Contains(out, c.want) {
				t.Errorf("no %s in\n%s", c.want, out)
			}
		})
	}
}

func TestRejectFunctors(t *testing.T) {
	bad := `data Option[A any] { None(); Some(x A) }
pure func Lose[A, B any](f func(A) B, x Option[A]) Option[B] { switch x { case None(): return None[B](); case Some(y): return None[B]() } }
`
	for name, c := range map[string]struct{ src, want string }{
		"an unlawful functor": {bad + `proof LoseIdentity[A any](x Option[A]) Path(Option[A], Lose[A, A](Identity[A], x), x) { switch x { case None(): return Stay[Option[A]](None()); case Some(y): return Stay[Option[A]](Some(y)) } }`,
			"type mismatch"},
		"a missing law":                {bad + `pure var Bad = Functor[Option]{Map: Lose}`, "has no proof MapIdentity"},
		"the law of something else":    {bad + `pure var Bad = Functor[Option]{Map: Lose, MapIdentity: MapSliceIdentity}`, "type mismatch"},
		"an unknown field":             {`pure var Bad = Functor[Slice]{Map: MapSlice, MapIdentity: MapSliceIdentity, X: MapSlice}`, "no field X"},
		"dropping half of a slice":     {`proof P[A any](xs []A) Path([]A, Build[A](0, func(i int) A { return xs[i] }), xs) { return Stay[[]A](xs) }`, "type mismatch"},
		"reversing isn't the identity": {`proof P[A any](xs []A) Path([]A, Build[A](len(xs), func(i int) A { return xs[len(xs)-1-i] }), xs) { return Stay[[]A](xs) }`, ""},
		"Build out of range":           {`pure func G(xs []int) []int { return Build[int](len(xs)+1, func(i int) int { return xs[i] }) }`, "can't prove"},
		"Build of a negative length":   {`pure func G(n int) []int { return Build[int](n, func(i int) int { return i }) }`, "isn't negative"},
		"the wrong functor, from Go":   {`func G() { Twice[Slice, ReaderFunctor[int]](nil, nil) }`, "type mismatch"},
		"a false law, from Go": {bad + `pure func One[F[_] any, Map func[A, B any](f func(A) B, x F[A]) F[B], Law func[A any](x F[A]) Path(F[A], Map[A, A](Identity[A], x), x), A any](x F[A]) F[A] { return x }
func G() { One[Option, Lose, MapSliceIdentity](None[int]()) }`, "type mismatch"},
		"no functor given, from Go": {`func G() { Twice(nil, []int{1}) }`, "must be given"},
		"an ordinary type as F":     {`func G() { Twice[int, SliceFunctor](nil, 1) }`, "type mismatch"},
		"a bundle at run time":      {`pure func G[F[_] any](m Functor[F], x int) int { return x }`, "only at compile time"},
		"a bundle in plain Go":      {`func G() { _ = SliceFunctor }`, "only at compile time"},
		"a law at run time":         {`pure func G[F[_] any, M Functor[F]](x F[int]) F[int] { return M.MapIdentity[int](x)(0) }`, "proofs are erased"},
		"a proof as a function": {`proof P[A, B any](f func(A) B, xs Slice[A]) Slice[B] { return MapSlice[A, B](f, xs) }
pure var Bad = Functor[Slice]{Map: P, MapIdentity: MapSliceIdentity}`, "proofs are erased"},
		"a bundle that mentions itself":  {`pure type Loop struct { X func(Loop) int }`, "can't be part of another one"},
		"a type that takes itself apart": {`data Bad { Make(f func(Bad) int) }`, ""},
		"recursion on the same value": {bad + `data Nat { Zero(); Succ(n Nat) }
pure func F(n Nat) int { switch n { case Zero(): return 0; case Succ(m): return F(n) } }`, "taken out by the switch"},
		"Build redefined": {"func Build() {}\npure func G() []int { return Build[int](1, func(i int) int { return i }) }", "redefined"},
	} {
		t.Run(name, func(t *testing.T) {
			_, out, err := process("f.cube", []byte(functors+c.src))
			if err == nil {
				t.Fatalf("accepted:\n%s", out)
			}
			if !strings.Contains(err.Error(), c.want) {
				t.Errorf("want %q, got %v", c.want, err)
			}
			if strings.Contains(err.Error(), "after erasing") {
				t.Errorf("found only by Go: %v", err)
			}
		})
	}
}

// The example, run by the real Go toolchain.
func TestFunctorExample(t *testing.T) {
	src, err := os.ReadFile("examples/functor.cube")
	if err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(t.TempDir(), "main.go")
	if err := os.WriteFile(file, []byte(compile(t, string(src))), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command("go", "run", file).CombinedOutput()
	if want := "[3 4 5]\nhello!!\n12 -1 32 \n"; err != nil || string(out) != want {
		t.Errorf("%v: got %q, want %q", err, out, want)
	}
}
