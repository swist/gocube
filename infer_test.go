package main

import (
	"strings"
	"testing"
)

const inferPrelude = functors + `data Option[A any] { None(); Some(x A) }
data Either[L, R any] { Left(l L); Right(r R) }
data List[A any] { Nil(); Cons(head A, tail List[A]) }
pure func OrElse[A any](box Option[A], fallback A) A { switch box { case None(): return fallback; case Some(x): return x } }
pure func First[A, B any](x A, y B) A { return x }
pure func Make[A any](n int) Option[A] { return None[A]() }
pure func Then[A, B, C any](f func(A) B, g func(B) C) func(A) C { return func(x A) C { return g(f(x)) } }
`

func TestInfer(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		"from an argument":          {`pure func G(xs []int) []int { return Identity(xs) }`, "Identity[[]int](xs)"},
		"from a function argument":  {`pure func G[A any](f func(A) int, xs []A) []int { return MapSlice(f, xs) }`, "MapSlice[A, int](f, xs)"},
		"a generic argument":        {`pure func G(xs []int) []int { return MapSlice(Identity, xs) }`, "MapSlice[int, int](Identity[int], xs)"},
		"half of the brackets":      {`pure func G(xs []int) []int { return First[[]int](xs, true) }`, "First[[]int, bool](xs, true)"},
		"static ones stay":          {`pure func G(xs []int) []int { return Twice[Slice, SliceFunctor](Identity, xs) }`, "Twice_SliceFunctor[int](Identity[int], xs)"},
		"through a bundle":          {`pure func G[F[_] any, M Functor[F], B any](x F[B]) F[B] { return M.Map(Identity, x) }`, ""},
		"None as an argument":       {`pure func G() int { return OrElse(None(), 3) }`, "OrElse[int](None[int](), 3)"},
		"None as a result":          {`pure func G() Option[bool] { return None() }`, "None[bool]()"},
		"from the result only":      {`pure func G() Option[bool] { return Make(3) }`, "Make[bool](3)"},
		"a constructor Go can't do": {`pure func G(x int) Either[int, bool] { return Left(x) }`, "Left[int, bool](x)"},
		"recursion": {`pure func Len[A any](xs List[A]) int { switch xs { case Nil(): return 0; case Cons(x, rest): return 1 + Len(rest) } }
func H() int { return Len(Cons(true, Nil[bool]())) }`, "1 + Len[A](rest)"},
		"a function type": {`pure func G(f func(int) bool) func(int) bool { return Identity(f) }`, "Identity[func(int) bool](f)"},
		"with a contract": {`pure func At[A any](xs []A, i int) A
	requires 0 <= i && i < len(xs)
{ return xs[i] }
pure func G(xs []int) int { if len(xs) > 2 { return At(xs, 2) }; return 0 }`, "At[int](xs, 2)"},
		"in a proof, from the ends of a path":    {`proof P[A any](x A) Path(Option[A], Some(x), Some(x)) { return Stay(Some(x)) }`, ""},
		"in a proof, a path through a function":  {`proof P[A any](xs []A) Path([]A, MapSlice(Identity, xs), xs) { return SliceFunctor.MapIdentity(xs) }`, ""},
		"in a proof, walking along the result":   {`proof P[A any](x A) Path(A, x, x) { return func(along Interval) A { return Stay(x)(along) } }`, ""},
		"after a plain Go func that isn't ours":  {"func plain[T any](x T) T { return x }\npure func G(x int) int { return Identity(x) }\nfunc H() { plain(1) }", "Identity[int](x)"},
		"two composed functions, left to right":  {`pure func G(f func(int) bool, g func(bool) []int) func(int) []int { return Then(f, g) }`, "Then[int, bool, []int](f, g)"},
		"deep nesting, without taking for ever":  {`pure func G(x int) int { return ` + strings.Repeat("Identity(", 60) + "x" + strings.Repeat(")", 60) + ` }`, "Identity[int](Identity[int](x))"},
		"deep nesting of what can't be inferred": {`pure func G() Option[Option[Option[Option[int]]]] { return Some(Some(Some(None()))) }`, "None[int]()"},
	} {
		t.Run(name, func(t *testing.T) {
			src := inferPrelude + c.src
			out := compile(t, src)
			if !strings.Contains(out, c.want) {
				t.Errorf("no %s in\n%s", c.want, out[strings.Index(out, "func Then"):])
			}
			if before, _, _ := strings.Cut(out, "//line"); strings.Count(before, "\n") < strings.Count(src, "\n") {
				t.Error("lines moved")
			}
		})
	}
}

func TestInferRejects(t *testing.T) {
	for name, c := range map[string]struct{ src, want string }{
		"any as a type of itself":     {`proof P(x int) any { return Identity(int) }`, "can't work out"},
		"any inside a type":           {`proof P(f func(int) any) func(int) any { return Identity(f) }`, "can't work out"},
		"the interval as a type":      {`proof P[A any](x A) Path(A, x, x) { return func(along Interval) A { return First(x, along) } }`, "can't work out"},
		"calling a type":              {`pure func G() int { return int(3, 4) }`, "too many arguments"},
		"nothing to go on":            {`pure func G() int { return First(3, None()) }`, "can't work out the type arguments of None"},
		"nothing to go on, deep down": {`pure func G() int { return First(3, ` + strings.Repeat("Identity(", 60) + "None()" + strings.Repeat(")", 60) + `) }`, "type arguments of None"},
		"arguments that disagree":     {`pure func G() int { return OrElse(Some(true), 3) }`, "type mismatch"},
		"the wrong result":            {`pure func G() bool { return Identity(3) }`, "type mismatch"},
		"the error in an argument":    {`pure func G() int { return Identity(missing) }`, "undefined: missing"},
		"a static one missing":        {`pure func G(xs []int) []int { return Twice(Identity, xs) }`, "needs its argument F in [ ]"},
		"a type that is out of scope": {`proof P(f func(A any, x A) Option[A]) int { return Identity(f) }`, ""},
		"a hidden type":               {`pure func G[A any](x A) int { return func(A int) int { return First(A, x) }(3) }`, "write the type arguments"},
		"a proof still has to hold":   {`proof P[A any](xs []A) Path([]A, Build[A](0, func(i int) A { return xs[i] }), xs) { return Stay(xs) }`, "type mismatch"},
		"an error in plain Go":        {"pure func G(x int) int { return Identity(x) }\nfunc H() { _ = Twice[Slice, ReaderFunctor[int]] }", "type mismatch"},
	} {
		t.Run(name, func(t *testing.T) {
			_, out, err := process("f.cube", []byte(inferPrelude+c.src))
			if err == nil {
				t.Fatalf("accepted:\n%s", out)
			}
			if !strings.Contains(err.Error(), c.want) || strings.Contains(err.Error(), "bug in gocube") {
				t.Errorf("want %q, got %v", c.want, err)
			}
			t.Log(err)
		})
	}
}
