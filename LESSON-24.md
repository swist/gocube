# Lesson 24: timeouts, quit channels and other ordinary concurrency

```sh
go run . check examples/lesson24.cube
```

Lessons 15 to 20 taught the checker about channels, but you had to write your Go a certain way. Now it knows the ways that most Go is written. With this, 89 of the 94 programs in [`tour/`](tour) pass. The other five never will: they hang, leak a goroutine, panic or don't compile.

## Wait for an answer, but not for ever

This needs no contract at all:

```go
checked func Ask(ctx context.Context, n int) (int, error) {
	c := make(chan answer, 1)
	go func() {
		r, err := slow(n)
		c <- answer{r, err}
	}()
	select {
	case a := <-c:
		return a.n, a.err
	case <-ctx.Done():
		return 0, ctx.Err()
	case <-time.After(time.Second):
		return 0, errors.New("too slow")
	}
}
```

The `1` in `make` matters. Without it, nobody receives the answer if the context ends first, and the goroutine waits for ever. It's a common leak in real Go, and the checker finds it:

```
possible deadlock: this waits until somebody receives from c, and maybe nobody does
    Ask ends on line 26, and may leave something in c by then. ... Or give it room for the most that are ever sent, as in  make(chan T, 1).
```

It counts the sends on each path. If the goroutine has an `if` that sends nothing, `<-c` alone is refused.

## `wg.Add` and `wg.Done`

```go
var wg sync.WaitGroup
wg.Add(len(names))
for _, name := range names {
	go func(s string) {
		defer wg.Done()
		fmt.Println("hello", s)
	}(name)
}
wg.Wait()
```

For the checker this is the same as `wg.Go(func() { ... })`. It accepts `Add` only if you can see that the numbers agree: `Add(1)` with one goroutine after it, or `Add(n)` before a loop of `n` rounds that starts one in each.

## One value from each

```go
checked func sum(xs []int, c chan int)
	requires reads(xs) && sends(c) && 1 <= owed(c)
	ensures owed(c) == old(owed(c)) - 1
```

A caller of `sum` has to know that it sends one value. So `sum` says so: one less is owed afterwards. The func that makes the channel says how many there are in all, with `promise owed(c) == 2`, and then it may receive two.

You only have to write `promise` if other funcs or loops do the sending. If all sends are in the func with the `make`, the checker counts them.

## Go on until somebody says stop

```go
checked func fibonacci(c, quit chan int)
	preserves owns(<-quit)
	requires sends(c) && coming(quit) == 1
	ensures coming(quit) == 0
{
	x, y := 0, 1
	for {
		select {
		case c <- x:
			x, y = y, x+y
		case <-quit:
			return
		}
	}
}
```

The loop has no end that you can count to. It ends because one value is still coming on `quit`. The other side needs `promise owed(quit) == 1`, and has to receive from `c` until it sends that.

`case <-ctx.Done()` works in the same way, as in lesson 19, and so does `case <-time.After(...)`, if the timer is made before the loop. A new timer in each round is refused, because it starts again each time.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `make(chan T, 1)` | room for all that's sent, so no send ever waits | none | a `Promise`: whoever resolves it doesn't wait |
| `ensures owed(c) == old(owed(c)) - 1` | this func sends exactly one | a state monad's postcondition | none |
| `requires coming(quit) == 1` | one value will arrive | a hypothesis `h : n = 1` | none |
| `requires ends(ctx)` | this context surely ends some day | none | an `AbortSignal` that surely aborts |

## The price

### 1. What you have to write

- **`owed` in the contract of a func that sends a fixed number of values**, and `promise` where the channel is made.
- **An invariant if a loop does the sending**: `invariant owed(done) == len(urls) - i`, and the same with `coming` where they are received. The web crawler in `tour/` has both.
- **`preserves owns(<-quit)` and the counts for a quit channel.** A channel that is closed instead of sent on needs less.

### 2. Correct code is refused

- **A `*sync.WaitGroup` as an argument.** Start the goroutine with a func literal that calls yours.
- **`Add` with a number that takes some thinking**, or `Add` inside an `if` with the goroutine outside.
- **A channel as a semaphore**, `sem <- struct{}{}` and `<-sem` to limit how many run at once.
- **Sends in a loop into a channel with room for all**, unless there's a promise with an invariant.
- **A goroutine that waits for a `WaitGroup` that isn't of the code right around it.**
- **`go f(xs)` with a slice that you only borrowed**, even if you receive the result before you return. `wg.Go` and `wg.Wait` work.
- **`time.NewTicker` and `time.NewTimer`**, until you write contracts for them. `time.Tick` is there.

### 3. What isn't proved

- **How long anything takes.** "It ends" may be next year.
- **Which of two cases a select takes**, or that both get their turn.
- **What the values are.** `Total` returns the right sum only if you believe the code.

### 4. What is trusted

- **That a timer fires**: `time.After` once, and `time.Tick` again and again.
- **That a context with a timeout ends**, and that `cancel` ends one, from the contracts for `context` in `std/`. Before this lesson you had to write those yourself.

## Does it work?

`TestHangsRandom` changes working programs at random, runs those that the checker still accepts, and looks for goroutines that never end. It now also writes quit channels, `Add` and `Done`, timers, and channels with room for one value.

That found two mistakes. The first was new. The second had been there since lesson 17: a goroutine inside of another one could wait for a group that it was itself part of, and hang.

```go
wg.Go(func() { go func() { wg.Wait(); close(b) }() })
wg.Go(func() { for range b { } })
wg.Wait()
```

Both are fixed. After that, 9,000 random programs gave no more. About 1,700 of those were accepted, and all of them ended. That's no proof that there are no others.
