# Lesson 9: structs you can trust, and shorter proofs

```sh
go run . check examples/lesson9.cube
go run . erase examples/lesson9.cube
```

## A struct with a requires

```go
pure type Slot struct {
	Length int
	Index  int
} requires 0 <= Index && Index < Length
```

This is a dependent record. It has a hidden last field, a proof that the index fits, whose type mentions the two fields above it. In Lean:

```lean
structure Slot where
  length : Int
  index  : Int
  fits   : 0 ≤ index ∧ index < length
```

You never write the proof. Making a slot that might not fit is an error, and having one means that you know it fits:

```go
pure func At(xs []int, s Slot) int
	requires len(xs) == s.Length
{
	return xs[s.Index]    // no check needed
}
```

Try `Index: length` in `Clamp`:

```
can't prove what Slot requires
    need  (0 <= length && length < length)
```

Go gets `type Slot struct { Length int; Index int }`, and nothing is checked while the program runs.

## x == y

Where a type is needed, `x == y` is the type of paths from `x` to `y`. Where a `bool` is needed, it's Go's `==`.

| Before | Now | Closest in TypeScript |
|---|---|---|
| `Path(bool, Not(Not(b)), b)` | `Not(Not(b)) == b` | `Equal<Not<Not<true>>, true>`, and once more for `false` |
| `Path(any, bool, Light)` | `bool == Light` | `Equal<boolean, Light>`, which is `false` |
| `func(x A) Path(B, f(x), g(x))` | `func(x A) f(x) == g(x)` | none, a test can only try some values of `x` |

In the TypeScript column, `Equal` is the trick from lesson 1, and the other two are:

```ts
type Not<B extends boolean> = B extends true ? false : true
type Light = 'off' | 'on'
```

`tsc` can check `Not` at `true` and at `false`, but it can't prove it for a `B` it doesn't know. And it says that `boolean` and `Light` differ, because it compares the types themselves. Here they're equal because you can convert between them without loss.

`Path(x, y)` works too, and so does the long `Path(A, x, y)`. You need the long one if neither side says what its type is, as in `None() == None()`.

The `bool` kind only takes ints and bools in checked code. On a `Bag`, Go's `==` could tell apart two bags that `Swap` says are equal.

## Two structs are equal if their fields are

```go
proof SameSlot(s, t Slot, lengths s.Length == t.Length, indexes s.Index == t.Index) s == t {
	return func(along Interval) Slot {
		return Slot{Length: lengths(along), Index: indexes(along)}
	}
}
```

A path between records is a record of paths. The slot has to fit at every point on the way, and the checker sees that it does: a path between ints can't move, so `indexes(along)` is `s.Index` all along.

## Limits

- **Ordinary Go can still make a bad one**, such as `Slot{}` or `Slot{3, 7}`. Keep the fields lower case and export a function that checks.
- **In checked code, give every field.** Go would make a missing one zero, and that may not fit.
- **No pointers yet.** They come in [lesson 10](LESSON-10.md), and so does assigning to a field.
- **A struct that holds functions or proofs**, without a `requires`, exists only while checking, like `Functor`.
- **More to trust:** the prover now also uses what a struct requires, and that paths between ints stand still. As before, it is tested and not proved.

## Your turn

`examples/exercise7.cube`: give `Span` the right `requires`, then prove that two spans with the same ends are equal.
