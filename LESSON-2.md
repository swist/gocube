# Lesson 2: transport

```sh
go run . check examples/lesson2.cube
```

## Types can slide

In lesson 1, `xToY Path(A, x, y)` was a curve through the values of `A`. Types are values too, so a path can also run through types: `aToB Path(any, A, B)` is a line of types `aToB(along)` that starts at `A` and ends at `B`.

Transport says: if you have a value at one end of such a line, you can carry it to the other end.

```
types     A ~~~~~ aToB(along) ~~~~~ B
values    a ~~~~~~~~~~~~~~~~~~~~~~> Cast(aToB, a)
        along = 0               along = 1
```

The checker gets one new primitive, `Transport`. Papers call it `coe`, short for coercion:

```
Transport(line, from, to, value)
           |     |    |   └ something in the type at `from`
           |     |    └ where to stop; the result is in the type there
           |     └ where to start
           └ a function from Interval to types
```

| Lean | Here | Closest in TypeScript |
|---|---|---|
| `p ▸ a`, moving `A` to `B` | `Transport(func(along Interval) any { return p(along) }, 0, 1, a)` | `a as unknown as B` |
| `p.symm ▸ b`, moving back | the same line, from `1` to `0` | `b as unknown as A` |
| `p ▸ px`, moving `P x` to `P y` | `Transport(func(along Interval) any { return P(p(along)) }, 0, 1, px)` | `px as unknown as P<Y>`, where `X` and `Y` are types |

The TypeScript column is only an analogy. A cast needs no proof and never changes the value. `Transport` needs the path, and it can run a conversion. Even with an `Equal<A, B>` from lesson 1 in hand, `tsc` won't let a generic function return its `A` as a `B` without the cast.

The difference is in what `▸` can do afterwards. Lean's disappears only when both ends are already the same by `rfl`. `Transport` can also compute when they aren't, by looking at the shape of the type: moving a function gives you a new function, whatever the path was.

## Symmetry, unstuck

Lesson 1 left you needing `Path(A, y, x)` from `xToY`, with no way to run it backwards. The trick is to leave `xToY` alone and slide a *type* along it:

```
along = 0:   Path(A, x, x)             we have this one, it's Stay
             Path(A, xToY(along), x)   slide the left end
along = 1:   Path(A, y, x)             this is the goal
```

```go
proof Reverse[A any](x, y A, xToY Path(A, x, y)) Path(A, y, x) {
	return Transport(func(along Interval) any { return Path(A, xToY(along), x) }, 0, 1, Stay[A](x))
}
```

In Lean that is `p ▸ rfl`.

## There and back

`RoundTrip` proves that casting from `A` to `B` and back loses nothing. The proof is a trip whose length is the slider: at `k = 0` you go nowhere and still have `a`, and at `k = 1` you go all the way and all the way back. So `from` and `to` may be variables, not just `0` and `1`.

## Moving a function writes the adapter

What does it mean to carry `f func(A) A` to the `B` end? Someone holding the result will pass it a `B`, so:

1. carry the argument back from `B` to `A`
2. call `f`
3. carry the result forward from `A` to `B`

You write this by hand in Go whenever you wrap a function in converters (`Adapt` in the example). Here the checker derives it from the type, and `MovedFunc` proves that by `Stay`: the two sides compute to the same thing.

## How the checker does it

Read `coe` in `core.go`. These are the main cases:

1. **`from` equals `to`:** return the value unchanged.
2. **The type is a function type:** wrap it, as above.
3. **The type is `any`:** a line that is constantly `any` moves nothing.
4. **Anything else:** stay stuck, and show up in errors as `Transport(...)`.

The typing rule is the `Transport` part of `infer` in `check.go`.

## Two things to know

- **Different paths can move values differently.** This is the Bool story: one path from `Bool` to `Bool` leaves values alone, another flips them. So the checker refuses to assume that two unrelated paths between `A` and `B` transport equally. We can't build the flipping path yet, because that takes univalence.
- **Transporting a path needs composition.** Its two ends move as well, and something has to keep them in place. That is `CloseBox`, in lesson 5.

## Your turn

`examples/exercise2.cube` is transitivity: a curve from `x` to `y` and one from `y` to `z` give one from `x` to `z`. It's the same trick as `Reverse`, sliding the right end. One type needs to change.
