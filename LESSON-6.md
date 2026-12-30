# Lesson 6: a conversion is a path

```sh
go run . check examples/lesson6.cube
```

From here on, type arguments can be left out: `Stay(x)` instead of `Stay[A](x)`.

## The second path from bool to bool

Two types convert back and forth and nothing is lost. Then there is a path between them:

```go
proof Flip() Path(any, bool, bool) {
	return PathFromConversion(bool, bool, Not, Not, NotNot, NotNot)
}
```

The arguments are the two types, there, back, and a proof for each round trip. `NotNot` says `!!b` is `b`.

`Transport` along that path **runs the conversion**:

```
      Flip                      standing still
bool ------> bool             bool ------> bool
true  |----> false            true  |----> true
```

So these are two different paths between the same two types, and `FlipIsNew` proves it. If they were equal, you could move `true` along both and get `false = true`:

```go
proof FlipIsNew(same Path(Path(any, bool, bool), Flip(), func(along Interval) any { return bool })) Path(bool, false, true) {
	return func(along Interval) bool { return Move(same(along), true) }
}
```

`Absurd` finishes the job: from `false = true` you get anything.

This is where we leave Lean. In Lean any two proofs of `Bool = Bool` are equal, so `FlipIsNew` would be a contradiction there. This is Voevodsky's **univalence**. In a cubical theory it computes, where older type theories had to assume it.

## Carry a theorem to another type

`Light` has two values, `Off` and `On`, and `BoolIsLight` is its path from `bool`. Now move `Not` along it:

```go
proof Toggle(along Interval) func(x BoolIsLight()(along)) BoolIsLight()(along) {
	return Transport(func(k Interval) any { return func(BoolIsLight()(k)) BoolIsLight()(k) }, 0, along, Not)
}
```

`Toggle(0)` is `Not`. `Toggle(1)` is a function on lights that nobody wrote, and it turns `Off()` into `On()`.

The theorem about it moves too:

```go
proof ToggleTwice(l Light) Path(Light, Toggle(1)(Toggle(1)(l)), l) {
	return Transport(func(along Interval) any {
		return func(x BoolIsLight()(along)) Path(BoolIsLight()(along), Toggle(along)(Toggle(along)(x)), x)
	}, 0, 1, NotNot)(l)
}
```

It proves something about lights from `NotNot`, without a `switch` on a light. For two values that's a party trick. The same move takes a theorem about a simple representation to a fast one.

## Lossy conversions are refused

`examples/lossy.cube` squeezes `Low`, `Medium` and `High` into a `bool`:

```
examples/lossy.cube:36:10: this path ends in the wrong place at along = 0
    have  Medium()
    want  Low()
```

`Medium` comes back as `Low`, so there is no round trip and no path.

## Counting trips round a circle

```go
data Circle {
	Base()
	Loop() Path(Circle, Base(), Base())
}
```

One point, and one path from it to itself. Is `Loop` really different from standing still? Build a type over each point of the circle: `int` over `Base`, and going round adds one.

```
      ...
       2
      /  one trip up
     1
    /    one trip up
   0
  ...
   ( )   the circle below
```

```go
proof Staircase(c Circle) any {
	switch c {
	case Base():
		return int
	case Loop()(along):
		return PathFromConversion(int, int, Next, Previous, NextAndBack, BackAndNext)(along)
	}
}
```

To count a trip, walk it on the staircase from floor 0:

```go
proof Trips(trip Path(Circle, Base(), Base())) int {
	return Transport(func(along Interval) any { return Staircase(trip(along)) }, 0, 1, 0)
}
```

The checker computes these:

| Trip | `Trips` |
|---|---|
| `Loop()` | 1 |
| `Join` of two loops | 2 |
| `Reverse` of a loop | -1 |
| two loops, then one reversed | 1 |

`LoopIsReal` follows: if the loop could shrink to a point, 1 would equal 0. In topology this is half of the proof that the fundamental group of the circle is ℤ. The other half says that two trips with the same count are equal, and we haven't proved that.

## What Go sees

None of the paths. `Not`, `ToLight`, `FromLight` and `Next` stay as ordinary functions, and everything marked `proof` is erased. `Toggle` is a `proof` as well, so Go can't call it. [Lesson 37](LESSON-37.md) puts `Transport` in a `pure func` instead, and then Go gets a function that runs the conversion.

## How the checker does it

All in `univalence.go`:

- **`VConv`** is the type part way along such a path. A value of it is a `B`, and at 0 also the `A` it came from.
- **`coeConv`** is `Transport` through it. Going up runs `there`. Coming back runs `back`, then uses the round-trip proof to close a box.
- **`coeJoined`** is `Transport` along joined paths: down one wall, across the cap, up the other.
- **`TestDimensionsAgree`** computes with an unknown dimension and fills in 0 or 1 afterwards, then compares that with filling it in first. A mistake in this kind of code tends to show up there.

## Limits

- `Transport` from an unknown dimension along a conversion doesn't compute. Neither does transport along a box of types with anything but one wall at each end. Some true proofs are refused because of that.
- `int` is Go's `int`, which wraps around. So `Trips` counts modulo 2^64.
- The checker is still tested, not proved sound. This is the most intricate part so far.

## Your turn

`examples/exercise6.cube` has two:

1. `OneUp` claims that `Next` undoes `Next`. Write the right `back`.
2. `FiveBack`: move 5 along `OneUp` from 1 to 0. Which number comes out? This one you can do without a laptop.

## Next

`.cube` files inside an ordinary Go package: `index.cube` next to your `.go` files generates `index.go`.

## Names

| Here | In papers | Lean | Closest in TypeScript |
|---|---|---|---|
| `PathFromConversion` | `ua` | none, and `propext` is its little sibling for propositions | none: a conversion never makes two types equal |
| there, back and two proofs | isomorphism, quasi-inverse | `Equiv` | `{ there: (a: A) => B; back: (b: B) => A }`, without the proofs, so a lossy one passes |
| `VConv` | V-types in Cartesian theories, `Glue` in Cubical Agda | | none |
| `Staircase` | universal cover | | none |
| `Trips` | winding number | | none |
