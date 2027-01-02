package main

import (
	"strings"
	"testing"
)

const fieldsBase = `
pure type Mine struct { Owned bool; Image string; Count int32 }
pure type Pair[A, B any] struct { X A; Y B }
pure type Inner struct { Two Pair[bool, bool]; Last bool }
pure type Listed struct { Names []string; N int }

proof Differ[A comparable](a, b A) int {
	if a == b {
		return 0
	}
	return 1
}

proof One[A any](a A) int { return 1 }

proof Distance[T struct](a, b T) int { return SumFields(Differ, a, b) }

proof AllOf[T struct](a T) int { return SumFields(One, a) }

pure func IsZero(n int) bool { return n == 0 }

pure func AtMost(a, b int) bool { return a <= b }

pure func Agree(a, b bool) bool { return a == b }
`

// twoWays is from lesson 41: what is true of every func for any type, and that the number of fields isn't such a func.
const twoWays = `
pure type Two struct { A, B bool }
pure type Nest struct { In Two }
pure func To(t Two) Nest { return Nest{t} }
pure func From(n Nest) Two { return n.In }
proof Line() Path(any, Two, Nest) { return PathFromConversion(Two, Nest, To, From, func(t Two) From(To(t)) == t { return Stay(t) }, func(n Nest) To(From(n)) == n { return Stay(n) }) }
proof SameCount(count func[T any](a T) int, t Two) count(t) == count(Nest{t}) {
	return func(i Interval) int {
		return count[Line()(i)](Transport(func(j Interval) any { return Line()(j) }, 0, i, t))
	}
}
pure func Mix(t Two) Two { return Two{t.A, t.A != t.B} }
proof MixTwice(t Two) Mix(Mix(t)) == t { return SameByLogic(Mix(Mix(t)), t) }
proof Mixed() Path(any, Two, Two) { return PathFromConversion(Two, Two, Mix, Mix, MixTwice, MixTwice) }
proof Before() Distance(Two{false, false}, Two{true, true}) == 2 { return Stay(2) }
proof After() Distance(Mix(Two{false, false}), Mix(Two{true, true})) == 1 { return Stay(1) }
proof SameDistance(d func[T any](a, b T) int, a, b Two) d(a, b) == d(Mix(a), Mix(b)) {
	return func(i Interval) int {
		return d[Mixed()(i)](Transport(func(j Interval) any { return Mixed()(j) }, 0, i, a), Transport(func(j Interval) any { return Mixed()(j) }, 0, i, b))
	}
}
`

func TestFields(t *testing.T) {
	for _, c := range []struct{ name, src, msg string }{
		{"counts them", `proof P() Distance(Mine{true, "a", 1}, Mine{false, "a", 2}) == 2 { return Stay(2) }`, ""},
		{"all of them", `proof P(m Mine) AllOf(m) == 3 { return Stay(3) }`, ""},
		{"a wrong count", `proof P() Distance(Mine{true, "a", 1}, Mine{false, "a", 2}) == 1 { return Stay(1) }`, "mismatch"},
		{"written out", `proof P(a, b Mine) Distance(a, b) == Differ(a.Owned, b.Owned) + Differ(a.Image, b.Image) + Differ(a.Count, b.Count) { return Stay(Distance(a, b)) }`, ""},
		{"zero means the same", `proof P(a, b Mine) Agree(IsZero(Distance(a, b)), a == b) == true { return ByLogic(Agree(IsZero(Distance(a, b)), a == b)) }`, ""},
		{"a triangle", `proof P(a, b, c Mine) AtMost(Distance(a, c), Distance(a, b) + Distance(b, c)) == true { return ByLogic(AtMost(Distance(a, c), Distance(a, b) + Distance(b, c))) }`, ""},
		{"too small a bound", `proof P(a, b Mine) AtMost(Distance(a, b), 2) == true { return ByLogic(AtMost(Distance(a, b), 2)) }`, "can't prove"},
		{"a struct in it counts once", `proof P() Distance(Inner{Pair[bool, bool]{true, true}, true}, Inner{Pair[bool, bool]{false, false}, true}) == 1 { return SameByLogic(Distance(Inner{Pair[bool, bool]{true, true}, true}, Inner{Pair[bool, bool]{false, false}, true}), 1) }`, ""},
		{"zero means the same, with a struct in it", `proof P(a, b Inner) Agree(IsZero(Distance(a, b)), a == b) == true { return ByLogic(Agree(IsZero(Distance(a, b)), a == b)) }`, ""},
		{"with type arguments", `proof P() Distance(Pair[int, string]{1, "a"}, Pair[int, string]{2, "b"}) == 2 { return Stay(2) }`, ""},
		{"nothing is known of any T", `proof P[T struct](a, b T) IsZero(Distance(a, b)) == true { return ByLogic(IsZero(Distance(a, b))) }`, "can't prove"},
		{"each T gets its own sum", `proof Three[T struct](a T, f func(a T) int) int { return f(a) }
proof P(a Mine, b Inner) Three(a, func(a Mine) int { return AllOf(a) }) + AllOf(b) == 5 { return Stay(5) }`, ""},

		// Two types with a path between them, and a different number of fields. If one of these went through, then 1 == 2.
		{"a type part of the way", `pure type Two struct { A, B bool }
pure type Nest struct { In Two }
pure func To(t Two) Nest { return Nest{t} }
pure func From(n Nest) Two { return n.In }
proof Line() Path(any, Two, Nest) { return PathFromConversion(Two, Nest, To, From, func(t Two) From(To(t)) == t { return Stay(t) }, func(n Nest) To(From(n)) == n { return Stay(n) }) }
proof P(x Two) Path(int, 2, 1) { return func(i Interval) int { return AllOf[Line()(i)](Transport(func(j Interval) any { return Line()(j) }, 0, i, x)) } }`, "needs a struct"},
		{"the same without naming it", `pure type Two struct { A, B bool }
pure type Nest struct { In Two }
pure func To(t Two) Nest { return Nest{t} }
pure func From(n Nest) Two { return n.In }
proof Line() Path(any, Two, Nest) { return PathFromConversion(Two, Nest, To, From, func(t Two) From(To(t)) == t { return Stay(t) }, func(n Nest) To(From(n)) == n { return Stay(n) }) }
proof P(x Two) Path(int, 2, 1) { return func(i Interval) int { return SumFields(One, Transport(func(j Interval) any { return Line()(j) }, 0, i, x)) } }`, "needs a struct"},
		{"the same, handed on as a func for that type", `pure type Two struct { A, B bool }
pure type Nest struct { In Two }
pure func To(t Two) Nest { return Nest{t} }
pure func From(n Nest) Two { return n.In }
proof Line() Path(any, Two, Nest) { return PathFromConversion(Two, Nest, To, From, func(t Two) From(To(t)) == t { return Stay(t) }, func(n Nest) To(From(n)) == n { return Stay(n) }) }
proof Count(i Interval) func(a Line()(i)) int { return AllOf }
proof P(x Two) Path(int, 2, 1) { return func(i Interval) int { return Count(i)(Transport(func(j Interval) any { return Line()(j) }, 0, i, x)) } }`, "needs a struct"},
		{"what every count for any type has to do", twoWays, ""},
		{"a count that works for any type", twoWays + `proof P(t Two) int { return SameCount(One, t)(0) }`, ""},
		{"a count of fields as one for any type", twoWays + `proof P(t Two) int { return SameCount(AllOf, t)(0) }`, "mismatch"},
		{"a distance as one for any type", twoWays + `proof P(a, b Two) int { return SameDistance(Distance, a, b)(0) }`, "mismatch"},
		{"handed on for a struct", `proof P() func(a Mine) int { return AllOf }`, ""},
		{"a float handed on as comparable", `proof Same[A comparable](a, b A) bool { return a == b }
proof P() func(a, b float64) bool { return Same }`, "needs a comparable type"},
		{"as a func of any", `proof P() func[T any](a T) int { return AllOf }`, "mismatch"},
		{"for any T", `proof P[T any](a T) int { return AllOf(a) }`, "only known to be any"},
		{"for a comparable T", `proof P[T comparable](a T) int { return AllOf(a) }`, "only known to be comparable"},
		{"struct as a type", `proof P(a, b Mine) Path(struct, Mine, Mine) { return Stay(Mine) }`, "only allowed"},

		{"an int", `proof P() int { return AllOf(3) }`, "it isn't one"},
		{"a slice in it", `proof P(a, b Listed) int { return Distance(a, b) }`, "can't be compared"},
		{"a func for one type", `proof Ints(a, b int) int { return 0 }
proof P(a, b Mine) int { return SumFields(Ints, a, b) }`, "fields of any type"},
		{"a func for too few", `proof P(a, b Mine) int { return SumFields(One, a, b) }`, "mismatch"},
		{"two types", `proof P(a Mine, b Inner) int { return SumFields(Differ, a, b) }`, "mismatch"},
		{"no struct", `proof P() int { return SumFields(Differ) }`, "at least one struct"},
		{"no arguments", `proof P() int { return SumFields }`, "at least one struct"},
		{"in a pure func", `pure func F(a, b Mine) int { return SumFields(Differ, a, b) }`, "only in a proof"},
		{"a pure func for a struct", `pure func F[T struct](a T) T { return a }`, "no such constraint"},
		{"a pure type for a struct", `pure type Box[T struct] struct { X T }`, "no such constraint"},
		{"data for a struct", `data Box[T struct] { Full(x T) }`, "no such constraint"},
	} {
		_, _, err := process(c.name, []byte(lesson6(t)+fieldsBase+c.src))
		if c.msg == "" && err != nil {
			t.Errorf("%s: %v", c.name, err)
		} else if c.msg != "" && err == nil {
			t.Errorf("%s: accepted", c.name)
		} else if c.msg != "" && !strings.Contains(err.Error(), c.msg) {
			t.Errorf("%s: wrong error: %v", c.name, err)
		}
	}
}
