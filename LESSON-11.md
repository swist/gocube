# Lesson 11: goroutines without races

```sh
go run . check examples/lesson11.cube
go run . erase examples/lesson11.cube > /tmp/lesson11.go && go run -race /tmp/lesson11.go
```

There is no new syntax in this lesson. You write ordinary goroutines, and the checker refuses the ones that race:

```go
checked func PayTwice(acc *Account)
	preserves owns(acc)
{
	same := acc
	var wg sync.WaitGroup
	wg.Go(func() { Deposit(acc, 5) })
	wg.Go(func() { Deposit(same, 7) })
	wg.Wait()
}
```

```
22:17: possible race: can't prove what Deposit requires: owns(acc)
    the goroutine started on line 21 has acc, and may still be using it
```

Both places are in the message, and it sees through the second name.

## A goroutine takes what it uses

| Go | What happens to ownership |
|---|---|
| `wg.Go(func() { ... })` | what the body changes is gone, and what it reads can only be read |
| `wg.Wait()` | everything comes back, with its new values |
| `go f(acc)` | the same as `wg.Go`, but it never comes back |

You don't write down what a goroutine needs. The checker runs the body where it's started and sees which memory it uses.

Reading together is fine, as in `Compare`. Writing next to a reader isn't:

```
31:2: possible race: can't prove that acc may be written to here
    the goroutine started on line 30 may still be reading acc
```

Rust has the same rule, and its scoped threads look much the same. Lean has nothing to compare it with, because values there don't change. Nor has TypeScript: its code runs on one thread, and workers get copies of ordinary objects.

## The parallel version equals the simple one

```go
checked func ParallelSum(left, right []int) int
	ensures result == SumBoth(left, right)
```

`SumBoth` is a pure func without goroutines. This says that the parallel version gives the same answer, for all inputs and however the goroutines are scheduled. Go's race detector can't tell you that, and neither can Rust's compiler.

## Why this works

If nobody else can touch the memory that a goroutine uses, it makes no difference *when* it runs. So the checker pretends that it runs all at once, at `Wait`. That is where its results become known.

It can't use them any earlier. A goroutine may still be running, or may never finish, and then nothing it promises has happened yet.

Read `routines.go`. `start` finds out what a body uses, and `wait` runs it and gives back the memory.

## Next to Go's race detector

`go test -race` reports the races that happen while your tests run. This reports the ones that could happen in any run, but only in checked code.

To compare them, 1,500 random programs with goroutines and aliases were run through both. The checker refused 928, and the race detector reported a race in each of those. It accepted 572, and the race detector found nothing in them. These programs are short and know all their values. In real code, the checker will also refuse some that are fine, because it can't prove it.

## Limits

- **Goroutines can only split up the work here.** Sharing comes with locks in [lesson 12](LESSON-12.md). So do channels, in [lesson 15](LESSON-15.md).
- **A `WaitGroup` stays in its function.** You can't pass it on, and only `Go` and `Wait` work. One goroutine may `Wait` for it instead of the func that made it.
- **Goroutines that a loop starts may only read what they share**, unless each round waits for its own. One goroutine per element of a slice needs ownership of slice elements first.
- **A goroutine can't use a variable that changes**, not even a loop's `i`, which would be safe. Copy it first: `n := i`. To get a result out, write it through a pointer.
- **Nothing here looks for goroutines that never end.** [Lesson 17](LESSON-17.md) is about those that wait for ever, and [lesson 18](LESSON-18.md) about loops.

## Your turn

`examples/exercise9.cube` has a race. Move one line to fix it.
