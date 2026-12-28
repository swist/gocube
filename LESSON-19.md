# Lesson 19: who calls cancel

```sh
go run . check examples/lesson19.cube
```

[Lesson 18](LESSON-18.md) was about contexts that end by themselves, after a timeout. Most don't. They end because somebody calls `cancel()`:

```go
checked func PollWhileWorking() {
	ctx, cancel := context.WithCancel(context.Background())
	var wg sync.WaitGroup
	wg.Go(func() { Poll(ctx) })
	work()
	cancel()
	wg.Wait()
}
```

This passes, and there is nothing to write. `Poll` has a loop with `until ended(ctx)`, so it waits for the end of `ctx`. The checker looks for who brings that about, and whether they get there.

Swap the last two lines, and nobody gets there:

```
lesson19.cube:54:5: possible deadlock: these can all wait for each other
    PollWhileWorking has to end ctx, but may be waiting on line 54 for goroutines to end
    the goroutine started on line 52, in Poll, has to end, but may be waiting on line 38 for the end of ctx
```

Leave `cancel()` out:

```
lesson19.cube:52:17: possible deadlock: Poll, called here, waits for the end of ctx, and that may never come
    PollWhileWorking ends on line 55 without calling the cancel func that it had. Call it on every way out, for example with  defer cancel()
```

## Take what you need, and leave

This is how most Go stops a pipeline early. In [lesson 17](LESSON-17.md) it was refused, and now it passes:

```go
checked func FirstAbove(limit int) int {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	for x := range Squares(ctx, Upto(ctx, 1000000)) {
		if x > limit {
			return x
		}
	}
	return 0
}
```

`Upto` and `Squares` each start a goroutine, which sends with a `select` that also has `case <-ctx.Done()`. When `FirstAbove` returns, both notice and stop. Take the `defer cancel()` out, or one of those cases, and it's refused, because a goroutine could wait for ever.

## What makes it work

One contract, which you write once:

```go
trusted func context.WithCancel(parent context.Context) (ctx context.Context, cancel context.CancelFunc)
	ensures owns(cancel)
	ensures !ends(cancel) || ends(ctx)
	ensures !ends(parent) || ends(ctx)
```

Read it as: you now have to call `cancel`. If that happens, `ctx` ends. It also does if `parent` ends.

`owns(cancel)` is the duty to call it, like `owns(ch)` is the duty to close `ch` in lesson 17. It moves in the same ways:

| | Who has to call it |
|---|---|
| `cancel()` or `defer cancel()` | you, and now it's done |
| `go func() { work(); cancel() }()` | that goroutine, if it calls it on every path |
| `go func() { if failed { cancel() } }()` | still you |
| `StopLater(cancel)`, which says `requires owns(stop)` | `StopLater` |
| in a struct that says `requires owns(stop)` | whoever owns that struct |

There is one difference from a channel. Closing twice crashes, but cancelling twice is fine. So anybody may call `cancel`, also without the duty.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `owns(cancel)` | I have to call it, or hand that on | none. A linear value, in languages that have those | `using`, which calls it for you at the end of the block |
| `!ends(cancel) \|\| ends(ctx)` | if it's called, `ctx` ends | `ends cancel → ends ctx` | none |

## The price

### 1. It's not in the contract

`Poll(ctx)` waits until `ctx` ends, and its signature doesn't say so. The checker knows, and tells every checked caller. **Ordinary Go that calls `Poll` with a context that never ends isn't warned.** If you want that in writing, add `requires ends(ctx)`. But then only contexts that end by themselves will do.

### 2. Correct programs are refused

- **Several senders on one channel, with a `WaitGroup`**, if the receiver leaves early. Each worker is safe because the receiver takes a value **or** leaves and cancels. With one sender the checker sees that. With a group in between, it doesn't.
- **Fields go by their name.** The `ctx` of one `Watcher` counts as the `ctx` of all of them. If one is never cancelled, the others are refused too.
- **`cancel()` in a loop** only counts if the loop ends there. The next round doesn't know that it was called.
- **A context from a slice, a map or a channel.** Nobody knows who ends it.
- **A goroutine that only cancels after an error** doesn't take the duty, so you still need your own `defer cancel()`. `go vet` wants that too.

### 3. It isn't found if nobody waits

If you never call `cancel` and no checked code waits for `ctx`, that isn't reported. It leaks a little memory. `go vet` finds many of those.

### 4. Something is still only believed

- **The contract of `WithCancel`** and its friends. If a `trusted func` says `ends(result)` about something that nobody ends, all of this is worthless.
- **"Some time" can be long**, as in lesson 18.
- **The checker.** These rules are new, and nobody has proved them.

## Does it work?

`TestHangsRandom` now also writes programs that cancel, in a goroutine, through a struct, twice, or not at all. In a run over 10,000 of those, 2,365 were accepted. Each ran six times, and none left a goroutine running. Of 721 that were refused, 630 did hang within two runs.

Its first run found a hole in the first version of these rules. This was accepted, and never ends:

```go
go Feed(ctx, a)                             // sends until ctx ends
go func() { for range a { }; close(b) }()   // receives until a is closed
<-b
cancel()
```

Nobody here is stuck. The first two are busy with each other for ever, while the last one waits. The checker took "there is always another value" for good enough. For one receive it is, but not for a `range`, which waits until there are no more. Now those are two different things to wait for.

Read `cancel.go`. `endedBy` finds out what a context ends with, and `cancels` handles the call.
