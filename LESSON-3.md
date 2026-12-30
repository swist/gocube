# Lesson 3: proving that Get never panics

```sh
go run . check examples/lesson3.cube
mkdir -p out && go run . erase examples/lesson3.cube > out/main.go
go run out/main.go
```

## A contract

```go
pure func Get(xs []int, i int) int
	requires 0 <= i && i < len(xs)
{
	return xs[i]
}
```

`xs[i]` panics unless `i` is in range, so the checker turns every index into two things to prove: `0 <= i` and `i < len(xs)`. `requires` is what the function may assume. In return, every checked caller has to prove it.

In Lean you'd pass the proof as an argument, `(h : 0 ≤ i ∧ i < xs.size)`. A `requires` is that same argument, left unnamed and filled in by the checker.

The contract is erased. What Go compiles is `func Get(xs []int, i int) int { return xs[i] }`.

## An if is where knowledge comes from

```go
pure func GetOr(xs []int, i int, fallback int) int {
	if 0 <= i && i < len(xs) {
		return Get(xs, i)      // here the condition is known to be true
	}
	return fallback            // here it is known to be false
}
```

This needs no contract, so anyone can call it with anything. TypeScript's narrowing works the same way, except that it narrows types and this narrows what is known about values.

`&&` and `||` stop early in Go, and the checker uses that. In `i >= 0 && i < len(xs) && xs[i] == 0`, the last part is only reached when the first two hold.

## Contracts chain

`Clamp` has an `ensures`, which is a promise about its `result`. `Nearest` calls `Get(xs, Clamp(i, len(xs)))`, and the checker sees that a clamped index meets what `Get` requires.

## It knows that int wraps

```
$ go run . check examples/overflow.cube
examples/overflow.cube:10:9: can't prove what is ensured of this result
    need  i < (i + 1)
    know  nothing
```

At the largest int, `i + 1` is the smallest int. The checker insists that a claim holds for both 32-bit and 64-bit `int`.

`examples/unsafe.cube` is the off-by-one version: it guards `i`, then reads `xs[i+1]`.

## How the checker does it

- **`mustProve` in `prove.go`.** To prove a goal, assume it's false, and look for a contradiction with what is known. If there is none, the goal may be wrong.
- **`smt.go` and `z3.go`.** [Z3](https://github.com/Z3Prover/z3) does the looking. It gets everything as one question: can all of this be true at the same time? An `x + 3` becomes a whole number `r`, with `r = x + 3 - 2^64 * k` for some whole number `k`, and `r` has to fit in an int. So Z3 knows that it may wrap around.
- **`If` in `check`, in `check.go`.** Each branch is checked with the condition added to what is known.

This does what Lean's `omega` does, and more of it. But `omega` gives a proof that something else rechecks, and here you have to trust the answer: Z3, and the way it's asked. As a test, thousands of random conditions that are true go in, and Z3 must never find a contradiction in them.

At first gocube had a prover of its own here. You can see it in the history, in `prove.go` and `linear.go`.

## Where the curves went

Safety didn't need them. They do explain one thing, which you met already: `true` and `false` are separate islands. `TrueNotFalse` in the example proves it. If there were a curve from `true` to `false`, you could slide a type from `A` to `B` along it, and turn anything into anything.

## What is and isn't promised

For checked functions, called with arguments that meet their `requires`, no index is out of range and no division is by zero. The limits are:

- **Unchecked callers aren't checked.** `main` is ordinary Go here, and nothing stops it calling `Get(xs, 99)`. Contracts are gone by then, so Go's own bounds check is what catches it. Give the functions at the edge no `requires`, like `GetOr`.
- **Functions you pass in can still panic,** for example if they are `nil`.
- **The Go supported is small:** `int`, `bool`, slices you only read, `if`, `return`, and calls to checked functions above. There are no loops or assignments until lesson 4, and no structs or pointers yet.
- **The arithmetic is limited.** It handles comparisons and adding or subtracting constants. `x + y`, `x * y` and `x / y` are treated as unknown numbers.

## Your turn

`examples/exercise3.cube` adds two neighbours, `xs[i] + xs[i+1]`. Find the weakest `requires` that makes it pass. If your first idea looks right and is refused, read the first error closely and remember that ints wrap.

## Next

Loops. You write an invariant, something true every time round, and the checker proves that it holds and that it's enough. That opens up sums, searches and parsers.
