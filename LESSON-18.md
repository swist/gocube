# Lesson 18: loops that end

```sh
go run . check examples/lesson18.cube
```

[Lesson 17](LESSON-17.md) finds everybody who waits for ever. This doesn't wait, so it wasn't found:

```go
for {
	if ready() {
		return nil
	}
	time.Sleep(pause)
}
```

It asks again and again, and maybe the answer never comes. That's called polling. Now every loop in a `checked func` needs a reason to end:

```
lesson18.cube:32:2: this loop may never end, because nothing says what ends it
    if it counts, say which number gets smaller every round:  decreases n
    if it polls, say what stops it:  until ended(ctx), or until ended(ch) for a channel that gets closed
```

## Most loops need nothing

| Loop | Why it ends |
|---|---|
| `for range` | a slice, a map or an int has an end, and lesson 17 looks for who closes a channel |
| `for i < n { i++ }` | `i` and `n` get closer every round |
| `for { x, ok := <-in; if !ok { return } }` | somebody closes `in` |
| `for { select { case <-ctx.Done(): return; ... } }` | `ctx` ends, if you know `ends(ctx)` |

For other loops that count, say what gets smaller. It may not go below 0:

```go
for n != 0
	invariant 0 <= n
	decreases n
```

## Polling

```go
checked func WaitReady(ctx context.Context) error
	requires ends(ctx)
{
	for
		until ended(ctx)
	{
		if err := ctx.Err(); err != nil {
			return err
		}
		if ready() {
			return nil
		}
		time.Sleep(pause)
	}
}
```

These two words look alike, but they're different:

| | Meaning | Who proves it |
|---|---|---|
| `ends(ctx)` | it ends some time | whoever calls this |
| `ended(ctx)` | it has ended by now | nobody, because it can change at any moment |

So `until ended(ctx)` asks two things.

**Does it end?** That is `ends(ctx)`. It's a fact that you get where the context is made, and pass on with `requires`. Call this `WaitReady` with just any context, and you get:

```
lesson18.cube:107:9: can't prove what WaitReady requires
    need  ends(ctx)
    know  ends(ctx2)
```

**Does the loop notice?** Whoever starts another round has to show that `ctx` hadn't ended when the last one began. Here that comes from `ctx.Err()`. Put a `continue` in front of it, and the loop may go on after the end:

```
lesson18.cube:33:15: this loop may never end: can't prove that there is no next round after ctx has ended
```

## Only "not yet" can be said

What has ended stays ended. So if `ctx` hasn't ended now, it hadn't a moment ago either. "Not yet" is safe to pass on to anybody who asks about an earlier moment. "It has ended" isn't, so you can only write `ended` with a `!`:

```go
trusted func (ctx context.Context) Err() error
	ensures err != nil || !ended(ctx)
```

Read it as "if there's no error, `ctx` hadn't ended when you called this". Your own funcs can say it too, and then a loop can leave the looking to them:

```go
checked func Step(ctx context.Context) bool
	ensures !result || !ended(ctx)
```

In Lean you'd do this with a number that says how many rounds are left at most. Here nobody knows that number. We only know that there is one.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `decreases n` | `n` gets smaller every round | `termination_by n` | none |
| `ends(ctx)` | there is a moment when it has ended | `∃ t, ended ctx t` | none |
| `!ended(ctx)` | it hadn't ended when the call began | `¬ ended ctx t₀` | none |
| `until ended(ctx)` | no next round after that | `termination_by t - now` | none |

## The price

### 1. Every caller hears about it

`requires ends(ctx)` goes up through all callers, to where the context is made. That can be a lot of signatures. Since [lesson 19](LESSON-19.md) you may leave it out, and then the checker looks for who ends `ctx`, but only as far as the checked code goes. If you want it in the contract, put it on a struct that keeps the context, and its methods don't need it:

```go
pure type Stream struct {
	ctx context.Context
	...
} requires ends(ctx)
```

### 2. `ends` is only for what ends by itself

That is a context with a timeout or a deadline. You can't prove `ends(ctx)` for one that somebody still has to cancel. [Lesson 19](LESSON-19.md) is about those.

### 3. Correct loops are refused

- **Asking under a lock.** `for { mu.Lock(); done := s.done; mu.Unlock(); if done { return } }` depends on somebody who sets `done`, and nobody looks for them.
- **Servers that should run for ever.** Give them a context, or write that func in ordinary Go.
- **A condition that calls a func**, as in `for i < xs.Len()`, needs a `decreases`.
- **Division.** The checker doesn't know that `n / 2` is smaller than `n`.

### 4. Something is still only believed

- **What `trusted.cube` says about `ends`.** If a func says `ensures ends(result)` about a context that nobody ends, everything here is worthless.
- **Luck.** If `<-ctx.Done()` and `<-in` are both possible, Go takes one at random. So `Serve` in the example may take a few more from `in` first, but it can't go on like that for ever.
- **"Some time" can be long.** A loop up to 9223372036854775807 ends too.
- **A func that calls itself for ever** isn't found, unless it's a `pure func`.
- **The checker.** These rules are new, and nobody has proved them.

## Does it work?

- **18,000 random loops that count**, with `break`, `continue` and loops inside loops. 3,503 were accepted, and all of them ended for each of 512 inputs.
- **10,000 random programs with goroutines**, as in lesson 17, but with loops that poll. 2,060 were accepted. Each ran six times, and nothing was left running.
- With the search for who closes the channel taken out, 26 of 5,000 programs were accepted although they hang, so the test does notice.

It also found an old mistake in how loops in a `pure func` were checked. This one was accepted, and never ends:

```go
for i < 5 && j < 5 {
	if b { i++; j = 0; b = false } else { j++; i = 0; b = true }
}
```

Each round, one of the two gets closer to 5. But it isn't the same one, and the other goes back to 0. A `pure func` that never ends can prove anything, so that was a serious hole. Now it has to be the same number every round.

Read `loops.go`. `beginRound` collects reasons why a loop could end, `endRound` crosses out those that a round doesn't keep, and `surely` looks at what is left.
