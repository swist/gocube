package main

import (
	"go/token"
	"os"
	"strings"
	"testing"
)

func lesson6(t *testing.T) string {
	src, err := os.ReadFile("examples/lesson6.cube")
	if err != nil {
		t.Fatal(err)
	}
	return string(src)
}

func TestUnivalenceReject(t *testing.T) {
	base := lesson6(t)
	for _, c := range []struct{ name, src, msg string }{
		{"lossy conversion", `pure func Yes(b bool) bool { return true }
proof P(b bool) Path(bool, Yes(Yes(b)), b) { return Stay[bool](true) }`, "mismatch"},
		{"back doesn't undo there", `proof P() Path(any, int, int) { return PathFromConversion(int, int, Next, Next, NextAndBack, BackAndNext) }`, "mismatch"},
		{"wrong count", `proof P() Path(int, Trips(Twice()), 3) { return Stay[int](3) }`, "mismatch"},
		{"flip taken for standing still", `proof P() Path(Path(any, bool, bool), Flip(), func(i Interval) any { return bool }) { return func(k, i Interval) any { return bool } }`, "wrong place"},
		{"flip moves true to true", `proof P() Path(bool, Move[bool, bool](Flip(), true), true) { return Stay[bool](true) }`, "mismatch"},
		{"loop taken for a point", `proof P() Path(Path(Circle, Base(), Base()), Loop(), Stay[Circle](Base())) { return func(k, i Interval) Circle { return Loop()(i) } }`, "wrong place"},
		{"b is known only in its branch", `proof P(b bool) Path(bool, b, true) { if b { return Stay[bool](true) }; return Stay[bool](true) }`, "mismatch"},
		{"a type part of the way isn't its end", `proof P(k Interval, x Flip()(k)) bool { return x }`, "mismatch"},
		{"box of types with a wall off the cap", `proof P() Path(any, bool, int) { return func(i Interval) any { return CloseBox(any, 0, 1, bool, When(i == 0, func(j Interval) any { return bool }), When(i == 1, func(j Interval) any { return int })) } }`, "stand on the cap"},
		{"conversion in a pure func", `pure func F(n int) int { return PathFromConversion(int, int, Next, Previous, NextAndBack, BackAndNext) }`, "only in a proof"},
	} {
		if _, _, err := process(c.name, []byte(base+c.src)); err == nil {
			t.Errorf("%s: accepted", c.name)
		} else if !strings.Contains(err.Error(), c.msg) {
			t.Errorf("%s: wrong error: %v", c.name, err)
		}
	}
}

func TestLossyExample(t *testing.T) {
	src, err := os.ReadFile("examples/lossy.cube")
	if err != nil {
		t.Fatal(err)
	}
	if _, _, err := process("lossy", src); err == nil || !strings.Contains(err.Error(), "Medium()") {
		t.Errorf("want an error about Medium(), got %v", err)
	}
}

// TestDimensionsAgree computes with an unknown dimension and then fills in 0 or
// 1, and compares that with filling it in first. If the two ever differed, the
// ends of a path would depend on how you ask, and something false could follow.
func TestDimensionsAgree(t *testing.T) {
	src := lesson6(t) + `
data Pair[A, B any] { Both(a A, b B) }
proof Moving(k Interval) Flip()(k) { return Transport(func(i Interval) any { return Flip()(i) }, 0, k, true) }
proof MovingBack(k Interval) Flip()(k) { return Transport(func(i Interval) any { return Flip()(i) }, 1, k, true) }
proof FromAnywhere(k Interval) bool { return Transport(func(i Interval) any { return Flip()(i) }, k, 1, Moving(k)) }
proof FromAnywhereBack(k Interval) bool { return Transport(func(i Interval) any { return Flip()(i) }, k, 0, MovingBack(k)) }
proof Tower(k Interval) Path(any, bool, bool) { return func(i Interval) any { return CloseBox(any, 0, k, Flip()(i), When(i == 0, func(j Interval) any { return bool }), When(i == 1, func(j Interval) any { return bool })) } }
proof UpTower(k Interval) bool { return Transport(func(i Interval) any { return Tower(k)(i) }, 0, 1, true) }
proof Across[A, B, C, D any](p Path(any, A, B), q Path(any, C, D), there func(i Interval, x p(i)) q(i), back func(i Interval, x q(i)) p(i), tb func(i Interval, x p(i)) Path(p(i), back(i, there(i, x)), x), bt func(i Interval, x q(i)) Path(q(i), there(i, back(i, x)), x), k Interval, x PathFromConversion(A, C, func(x A) C { return there(0, x) }, func(x C) A { return back(0, x) }, func(x A) Path(A, back(0, there(0, x)), x) { return tb(0, x) }, func(x C) Path(C, there(0, back(0, x)), x) { return bt(0, x) })(k)) PathFromConversion(B, D, func(x B) D { return there(1, x) }, func(x D) B { return back(1, x) }, func(x B) Path(B, back(1, there(1, x)), x) { return tb(1, x) }, func(x D) Path(D, there(1, back(1, x)), x) { return bt(1, x) })(k) {
	return Transport(func(i Interval) any { return PathFromConversion(p(i), q(i), func(x p(i)) q(i) { return there(i, x) }, func(x q(i)) p(i) { return back(i, x) }, 	func(x p(i)) Path(p(i), back(i, there(i, x)), x) { return tb(i, x) }, func(x q(i)) Path(q(i), there(i, back(i, x)), x) { return bt(i, x) })(k) }, 0, 1, x)
}
proof AcrossFlip(k Interval) Flip()(k) { return Across[bool, bool, bool, bool](func(i Interval) any { return bool }, func(i Interval) any { return bool }, func(i Interval, x bool) bool { return Not(x) }, func(i Interval, x bool) bool { return Not(x) }, func(i Interval, x bool) Path(bool, Not(Not(x)), x) { return NotNot(x) }, func(i Interval, x bool) Path(bool, Not(Not(x)), x) { return NotNot(x) }, k, Moving(k)) }
proof Boxed(k Interval) Flip()(k) { return CloseBox(Flip()(k), 0, 1, Moving(k), When(k == 0, func(j Interval) bool { return true }), When(k == 1, func(j Interval) bool { return false })) }
proof BoxedNoWalls(k Interval) Flip()(k) { return CloseBox(Flip()(k), 0, 1, Moving(k)) }
proof PairMoved(k Interval) Pair[Flip()(k), int] { return Transport(func(i Interval) any { return Pair[Flip()(i), int] }, 0, k, Both(true, 3)) }
pure type Two[A, B any] struct { First A; Second B }
proof StructMoved(k Interval, x Two[bool, int]) Two[Flip()(k), int] { return Transport(func(i Interval) any { return Two[Flip()(i), int] }, 0, k, x) }
proof StructMovedBack(k Interval, x Two[bool, int]) Two[Flip()(k), int] { return Transport(func(i Interval) any { return Two[Flip()(i), int] }, 1, k, x) }
proof SliceMoved(k Interval, xs []bool) []Flip()(k) { return Transport(func(i Interval) any { return []Flip()(i) }, 0, k, xs) }
proof SliceMovedBack(k Interval, xs []Two[bool, int]) []Two[Flip()(k), int] { return Transport(func(i Interval) any { return []Two[Flip()(i), int] }, 1, k, xs) }
`
	ck := newChecker()
	checkAll(t, ck, src)
	for _, name := range []string{"Moving", "MovingBack", "FromAnywhere", "FromAnywhereBack", "UpTower", "AcrossFlip", "Boxed", "BoxedNoWalls", "PairMoved", "StructMoved", "StructMovedBack", "SliceMoved", "SliceMovedBack"} {
		f := ck.Globals[name].Val
		for _, end := range []Value{none, all} {
			z := unknownDim()
			first, last := apply(f, end), replaceDim(apply(f, z), z, end)
			if !equal(0, first, last) {
				t.Errorf("%s: %s, but filling in later gives %s", name, show(nil, first), show(nil, last))
			}
			t.Logf("%s(%s) = %s", name, show(nil, end), show(nil, first))
		}
	}
}

func checkAll(t *testing.T, ck *Checker, src string) {
	t.Helper()
	fset := token.NewFileSet()
	defer func() {
		if r := recover(); r != nil {
			e, ok := r.(*Error)
			if !ok {
				panic(r)
			}
			t.Fatal(fset.Position(e.Pos), e.Msg)
		}
	}()
	decls, _ := parseFile(fset.AddFile("test", -1, len(src)), []byte(src), map[string]*Con{})
	for _, d := range decls {
		ck.decl(d)
	}
}
