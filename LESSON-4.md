# Lesson 4: loops

```sh
go run . check examples/lesson4.cube
mkdir -p out && go run . erase examples/lesson4.cube > out/main.go
go run out/main.go
```

## The problem

An `if` runs once, so the checker can look at each branch. A loop may run any number of times, and it can't look at every round. So it forgets what it knew about the variables the loop changes, and looks at *one* round that has to stand for all of them.

An **invariant** is what you ask it to remember: something true every time the loop's condition is about to be tested.

```go
pure func Sum(xs []int) int {
	total := 0
	i := 0
	for i < len(xs)
		invariant 0 <= i
	{
		total += xs[i]
		i++
	}
	return total
}
```

`xs[i]` needs `0 <= i` and `i < len(xs)`. The second is the loop's condition. The first isn't written anywhere: you know it because `i` starts at 0 and only goes up. The invariant says so.

## Three checks

| Check | For `Sum` |
|---|---|
| It's true when the loop starts | `0 <= 0` |
| A round keeps it | if `0 <= i` and `i < len(xs)`, then `0 <= i+1` |
| It's enough for what you need | `0 <= i` makes `xs[i]` safe |

The first two are induction. In Lean:

```lean
theorem inv (P : Nat → Prop) (start : P 0) (step : ∀ n, P n → P (n+1)) : ∀ n, P n
```

`P` is the invariant, and `n` counts rounds. After the loop, you know the invariant *and* that the condition is false.

## Every loop must end

The checker also proves that each loop finishes. This is not just tidiness. In a proof language, a function that never returns can claim to return anything, including a proof that `true` equals `false`. Lean asks for termination for the same reason.

Usually there's nothing to write. For `i < n`, it checks that `i` goes up or `n` goes down. If that isn't clear from the condition, add `decreases` with an int that gets smaller every round.

This finds a real bug, in `examples/endless.cube`:

```go
for i := 1; i <= n; i++ {
```

If `n` is the largest int, `i <= n` is always true. `i` wraps around and the loop never ends. With `i < n`, it's fine.

## What callers know

`IndexOf` promises that its result is `-1` or a valid index where `target` is. `ReplaceMissing` uses that to index a *different* slice of the same length. The `ensures` tells the caller all it needs, without looking inside the loop.

It doesn't promise that `-1` means the target is absent. That is a statement about every element, and contracts can't say "for every" yet.

## How the checker does it

Read `stmts.go`.

- **Assignment** makes a new variable that hides the old one, so `x = x + 1` causes no trouble in a theory without assignment.
- **`loop`** turns a loop into a function of the variables it changes. Going round again is a call to itself. The function starts by assuming the invariants, and has to prove them before calling itself.
- **`measure`** finds the reason why it ends.
- In `core.go`, `apply` can run a loop when it knows its inputs. That's why `Triangle(5)` equals `10` by standing still, which is `rfl`.

As a test, one function with nested loops, `break`, `continue` and shadowing is run on 280 inputs both by Go and by the checker, and they agree.

## Limits

- You can't assign to slice elements yet, so a sort is out of reach. That needs a model of memory, because two slices can share the same elements.
- Contracts can't say "for every element" yet.
- `x * y` is an unknown number to the prover, unless one of them is a constant. Binary search does go through, see `examples/search.cube`. With `(low + high) / 2` it's refused, because that sum can wrap around, which is [a famous mistake](https://research.google/blog/extra-extra-read-all-about-it-nearly-all-binary-searches-and-mergesorts-are-broken/).
- What follows an `if` is checked once per branch, so a function with many ifs in a row gets slow to check.

## Your turn

`examples/exercise4.cube` counts matches, and promises an answer between `0` and `len(xs)`. Add the invariant that proves it.

The obvious invariant is true, and is still refused. Being true every round isn't enough. It has to follow from *itself* plus one round of the loop.

## Next

There are two good directions, and both are about real Go:

1. **"For every" in contracts, and binary search.** This proves that code is right, not just safe.
2. **Structs and real `.go` files.** Contracts would live in comments, so your editor and `gofmt` keep working.
